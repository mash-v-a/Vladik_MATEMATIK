"""
VLADIK MATEMATIK v7.2 — Автономный математический движок
"""

import tkinter as tk
from tkinter import ttk, scrolledtext, messagebox, filedialog, simpledialog
import sympy as sp
import numpy as np
import matplotlib
matplotlib.use('TkAgg')
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
from matplotlib.figure import Figure

import re
import os
import sys
import json
import time
import signal
import platform
import multiprocessing as mp
import logging
import gc
from logging.handlers import RotatingFileHandler
from dataclasses import dataclass, asdict
from typing import Optional, Tuple, List, Any, Dict, TypedDict
from contextlib import contextmanager
from datetime import datetime
import warnings

warnings.filterwarnings('ignore')

try:
    from ctypes import windll
    windll.shcore.SetProcessDpiAwareness(1)
except Exception:
    pass

try:
    from scipy import optimize as scipy_optimize
    _SCIPY_OK = True
except ImportError:
    _SCIPY_OK = False

try:
    from sympy.parsing.sympy_parser import (
        parse_expr, standard_transformations,
        implicit_multiplication_application, convert_xor,
    )
    _TRANSFORMS = standard_transformations + (convert_xor, implicit_multiplication_application)
    _PARSER_OK = True
except ImportError:
    _PARSER_OK = False


# ════════════════════════════════════════════════════════════════════
# РЕСУРСЫ И КОНСТАНТЫ
# ════════════════════════════════════════════════════════════════════

def resource_path(relative_path: str) -> str:
    if hasattr(sys, '_MEIPASS'):
        return os.path.join(sys._MEIPASS, relative_path)
    return os.path.join(os.path.dirname(os.path.abspath(__file__)), relative_path)


ICON_ICO = resource_path("icon.ico")
ICON_PNG = resource_path("icon.png")

MAX_ABS_VALUE = 1e10
DEFAULT_POINTS_2D = 2000
DEFAULT_POINTS_3D = 60
MAX_CACHE_SIZE = 128
HISTORY_MAX = 200
SYMPY_TIMEOUT = 20
MAX_INPUT_LENGTH = 5000
MAX_FUNC_LABEL_LEN = 40

PLOT_COLORS = ['#6c5ce7', '#00b894', '#fdcb6e', '#e17055',
               '#0984e3', '#fd79a8', '#a29bfe', '#55efc4']

THEMES = {
    'dark': {
        'bg': '#0a0a0a', 'bg_secondary': '#0d0d0d', 'bg_tertiary': '#141414',
        'fg': '#ffffff', 'fg_secondary': '#b0b0b0', 'text_secondary': '#666666',
        'accent': '#cc0000', 'accent_hover': '#ff0000', 'accent_light': '#ff3333',
        'success': '#2ecc71', 'warning': '#f1c40f', 'error': '#e74c3c',
        'border': '#1a1a1a', 'input_bg': '#0d0d0d', 'output_bg': '#0a0a0a',
        'tab_active': '#cc0000', 'grid': '#2d2d2d',
    },
    'light': {
        'bg': '#f5f5f5', 'bg_secondary': '#ffffff', 'bg_tertiary': '#ebebeb',
        'fg': '#1a1a1a', 'fg_secondary': '#555555', 'text_secondary': '#888888',
        'accent': '#cc0000', 'accent_hover': '#ff0000', 'accent_light': '#e63946',
        'success': '#27ae60', 'warning': '#f39c12', 'error': '#c0392b',
        'border': '#d0d0d0', 'input_bg': '#ffffff', 'output_bg': '#fafafa',
        'tab_active': '#cc0000', 'grid': '#cccccc',
    },
}

CONFIG_DIR = os.path.expanduser("~/.vladik_math")
CONFIG_FILE = os.path.join(CONFIG_DIR, "config.json")
HISTORY_FILE = os.path.join(CONFIG_DIR, "history.json")
SESSION_FILE = os.path.join(CONFIG_DIR, "session.json")
LOG_FILE = os.path.join(CONFIG_DIR, "vladik.log")


def setup_logger() -> logging.Logger:
    os.makedirs(CONFIG_DIR, exist_ok=True)
    logger = logging.getLogger("vladik")
    if logger.handlers:
        return logger
    logger.setLevel(logging.INFO)
    fmt = logging.Formatter('%(asctime)s [%(levelname)s] %(message)s',
                            datefmt='%Y-%m-%d %H:%M:%S')
    try:
        fh = RotatingFileHandler(LOG_FILE, maxBytes=2_000_000,
                                 backupCount=3, encoding='utf-8')
        fh.setFormatter(fmt)
        logger.addHandler(fh)
    except Exception:
        pass
    return logger

log = setup_logger()


class TimeoutError_(Exception):
    pass


@contextmanager
def timeout(seconds: int):
    if platform.system() != "Windows" and hasattr(signal, 'SIGALRM'):
        def _h(signum, frame):
            raise TimeoutError_(f"Превышено время ({seconds} с)")
        old = signal.signal(signal.SIGALRM, _h)
        signal.alarm(seconds)
        try:
            yield
        finally:
            signal.alarm(0)
            signal.signal(signal.SIGALRM, old)
    else:
        yield


_LATEX_PATTERNS = [
    (re.compile(r'\\frac\{([^{}]+)\}\{([^{}]+)\}'), r'(\1)/(\2)'),
    (re.compile(r'\\sqrt\{([^}]+)\}'), r'√(\1)'),
    (re.compile(r'\\cdot'), '·'),
    (re.compile(r'\\times'), '×'),
    (re.compile(r'\\pm'), '±'),
    (re.compile(r'\\infty'), '∞'),
    (re.compile(r'\\pi'), 'π'),
    (re.compile(r'\\theta'), 'θ'),
    (re.compile(r'\\alpha'), 'α'),
    (re.compile(r'\\beta'), 'β'),
    (re.compile(r'\\lambda'), 'λ'),
    (re.compile(r'\\leq'), '≤'),
    (re.compile(r'\\geq'), '≥'),
    (re.compile(r'\\neq'), '≠'),
    (re.compile(r'\\approx'), '≈'),
    (re.compile(r'\\left|\\right'), ''),
    (re.compile(r'\\[a-zA-Z]+'), ''),
    (re.compile(r'\{|\}'), ''),
]


def latex_to_text(s: str) -> str:
    if not s:
        return s
    for pat, repl in _LATEX_PATTERNS:
        s = pat.sub(repl, s)
    return s


def clean_output(text: str) -> str:
    if not text:
        return ""
    text = re.sub(r'<\|.*?\|>', '', text)
    text = latex_to_text(text)
    return re.sub(r'\s+', ' ', text).strip()


def humanize_time(sec: float) -> str:
    if sec < 0.001:
        return "< 1 мс"
    if sec < 1:
        return f"{sec * 1000:.0f} мс"
    if sec < 60:
        return f"{sec:.2f} с"
    return f"{sec / 60:.1f} мин"


def truncate(s: str, n: int) -> str:
    return s if len(s) <= n else s[:n - 3] + "..."


def truncate_middle(s: str, n: int) -> str:
    if len(s) <= n:
        return s
    if n < 8:
        return s[:n]
    left = (n - 3) // 2
    right = n - 3 - left
    return s[:left] + "..." + s[-right:]


@dataclass
class AppConfig:
    theme: str = 'dark'
    window_width: int = 1500
    window_height: int = 900
    window_x: int = 80
    window_y: int = 80
    complex_mode: bool = False
    last_tab: str = 'equations'
    x_min: float = -10.0
    x_max: float = 10.0
    y_min: float = -5.0
    y_max: float = 5.0
    show_steps: bool = True
    save_session: bool = True

    @classmethod
    def load(cls) -> 'AppConfig':
        try:
            os.makedirs(CONFIG_DIR, exist_ok=True)
            if os.path.exists(CONFIG_FILE):
                with open(CONFIG_FILE, 'r', encoding='utf-8') as f:
                    data = json.load(f)
                return cls(**{k: v for k, v in data.items()
                              if k in cls.__dataclass_fields__})
        except Exception as e:
            log.warning("Конфиг не загружен: %s", e)
        return cls()

    def save(self):
        try:
            os.makedirs(CONFIG_DIR, exist_ok=True)
            with open(CONFIG_FILE, 'w', encoding='utf-8') as f:
                json.dump(asdict(self), f, indent=2, ensure_ascii=False)
        except Exception as e:
            log.warning("Конфиг не сохранён: %s", e)


@dataclass
class HistoryEntry:
    timestamp: str
    problem: str
    problem_type: str
    result: str
    success: bool
    elapsed: float
    engine: str = "SymPy"

    def to_dict(self) -> Dict:
        return asdict(self)


class History:
    def __init__(self, max_entries: int = HISTORY_MAX):
        self.max_entries = max_entries
        self.entries: List[HistoryEntry] = []
        self._dirty = False
        self._save_timer = None
        self._load()

    def _load(self):
        try:
            if os.path.exists(HISTORY_FILE):
                with open(HISTORY_FILE, 'r', encoding='utf-8') as f:
                    data = json.load(f)
                self.entries = [HistoryEntry(**e) for e in data]
        except Exception as e:
            log.warning("История не загружена: %s", e)
            self.entries = []

    def _save_now(self):
        try:
            os.makedirs(CONFIG_DIR, exist_ok=True)
            with open(HISTORY_FILE, 'w', encoding='utf-8') as f:
                json.dump([e.to_dict() for e in self.entries],
                          f, indent=2, ensure_ascii=False)
            self._dirty = False
        except Exception as e:
            log.warning("История не сохранена: %s", e)

    def _schedule_save(self):
        self._dirty = True
        if self._save_timer is not None:
            try:
                self._save_timer.cancel()
            except Exception:
                pass
        import threading
        self._save_timer = threading.Timer(2.0, self._save_now)
        self._save_timer.daemon = True
        self._save_timer.start()

    def flush(self):
        if self._save_timer is not None:
            try:
                self._save_timer.cancel()
            except Exception:
                pass
            self._save_timer = None
        if self._dirty:
            self._save_now()

    def add(self, entry: HistoryEntry):
        self.entries.insert(0, entry)
        self.entries = self.entries[:self.max_entries]
        self._schedule_save()

    def clear(self):
        self.entries = []
        self._save_now()


class Session:
    @staticmethod
    def load() -> Dict[str, Any]:
        try:
            if os.path.exists(SESSION_FILE):
                with open(SESSION_FILE, 'r', encoding='utf-8') as f:
                    return json.load(f)
        except Exception as e:
            log.warning("Сессия не загружена: %s", e)
        return {}

    @staticmethod
    def save(data: Dict[str, Any]):
        try:
            os.makedirs(CONFIG_DIR, exist_ok=True)
            with open(SESSION_FILE, 'w', encoding='utf-8') as f:
                json.dump(data, f, indent=2, ensure_ascii=False)
        except Exception as e:
            log.warning("Сессия не сохранена: %s", e)


class ParseError(ValueError):
    pass


class VladikCore:
    _FUNC_REPLACEMENTS = [
        (r'\bln\b', 'log'),
        (r'\babs\s*\(', 'Abs('),
        (r'\barcsin\b', 'asin'),
        (r'\barccos\b', 'acos'),
        (r'\barctan\b', 'atan'),
    ]

    def __init__(self):
        self._symbols: Dict[str, Any] = {}
        for name in ['x', 'y', 'z', 't', 'a', 'b', 'c', 'u', 'v', 'w',
                     'n', 'k', 'm', 'p', 'r', 's', 'l']:
            self._symbols[name] = sp.Symbol(name)
        self._symbols['n'] = sp.Symbol('n', integer=True, positive=True)
        self._symbols['k'] = sp.Symbol('k', integer=True, positive=True)
        self._symbols['m'] = sp.Symbol('m', integer=True, positive=True)
        self._symbols.update({
            'pi': sp.pi, 'π': sp.pi, 'e': sp.E,
            'inf': sp.oo, '∞': sp.oo, 'I': sp.I,
        })
        self._cache: Dict[str, sp.Expr] = {}

    def parse_expression(self, expr_str: str) -> sp.Expr:
        if not expr_str or not expr_str.strip():
            raise ParseError("Пустое выражение")
        if len(expr_str) > MAX_INPUT_LENGTH:
            raise ParseError(f"Слишком длинный ввод (> {MAX_INPUT_LENGTH})")

        key = re.sub(r'\s+', '', expr_str.strip().lower())
        if key in self._cache:
            return self._cache[key]

        s = expr_str.strip().replace('^', '**')
        for pat, repl in self._FUNC_REPLACEMENTS:
            s = re.sub(pat, repl, s)

        try:
            if _PARSER_OK:
                expr = parse_expr(s, local_dict=self._symbols,
                                  transformations=_TRANSFORMS, evaluate=True)
            else:
                expr = sp.sympify(s, locals=self._symbols)
        except Exception as e:
            log.warning("Parse error %r: %s", expr_str, e)
            raise ParseError(f"Ошибка парсинга: {e}")

        if len(self._cache) >= MAX_CACHE_SIZE:
            keys = list(self._cache.keys())[:MAX_CACHE_SIZE // 2]
            for k in keys:
                del self._cache[k]
        self._cache[key] = expr
        return expr

    @staticmethod
    def _safe_scalar(val) -> float:
        try:
            if np.iscomplexobj(val):
                val = np.real(val)
            fv = float(val)
            return np.nan if (not np.isfinite(fv) or abs(fv) > MAX_ABS_VALUE) else fv
        except Exception:
            return np.nan

    def compute_values(self, expr_str: str, var: str = 'x',
                       x_min: float = -10, x_max: float = 10,
                       n_points: int = DEFAULT_POINTS_2D) -> Tuple[np.ndarray, np.ndarray]:
        expr = self.parse_expression(expr_str)
        var_sym = self.get_symbol(var)
        f = sp.lambdify(var_sym, expr, modules=['numpy'])
        x_vals = np.linspace(x_min, x_max, n_points, dtype=np.float64)
        try:
            y_vals = f(x_vals)
        except Exception:
            y_vals = np.array([self._safe_scalar(f(x)) for x in x_vals])
        if np.iscomplexobj(y_vals):
            y_vals = np.real(y_vals)
        y_vals = np.asarray(y_vals, dtype=np.float64)
        with np.errstate(invalid='ignore', over='ignore'):
            y_vals = np.where(~np.isfinite(y_vals), np.nan, y_vals)
            y_vals = np.where(np.abs(y_vals) > MAX_ABS_VALUE, np.nan, y_vals)
        return x_vals, y_vals

    def plot_3d(self, expr_str: str, var1: str = 'x', var2: str = 'y',
                x_min: float = -5, x_max: float = 5,
                y_min: float = -5, y_max: float = 5
                ) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        expr = self.parse_expression(expr_str)
        f = sp.lambdify((self._symbols[var1], self._symbols[var2]),
                        expr, modules=['numpy'])
        n = DEFAULT_POINTS_3D
        x_vals = np.linspace(x_min, x_max, n)
        y_vals = np.linspace(y_min, y_max, n)
        X, Y = np.meshgrid(x_vals, y_vals)
        try:
            Z = f(X, Y)
        except Exception:
            Z = np.zeros_like(X)
            for i in range(X.shape[0]):
                for j in range(X.shape[1]):
                    try:
                        Z[i, j] = self._safe_scalar(f(X[i, j], Y[i, j]))
                    except Exception:
                        Z[i, j] = np.nan
        Z = np.asarray(Z, dtype=np.float64)
        with np.errstate(invalid='ignore'):
            Z = np.where(~np.isfinite(Z), np.nan, Z)
            Z = np.where(np.abs(Z) > MAX_ABS_VALUE, np.nan, Z)
        return X, Y, Z

    def get_symbol(self, name: str) -> sp.Symbol:
        if name not in self._symbols:
            self._symbols[name] = sp.Symbol(name)
        return self._symbols[name]

    @property
    def symbols(self) -> Dict[str, Any]:
        return dict(self._symbols)

    def get_all_symbols(self, text: str) -> List[sp.Symbol]:
        try:
            if '=' in text:
                l, r = text.split('=', 1)
                le = self.parse_expression(l)
                re_ = self.parse_expression(r)
                expr = le - re_
            else:
                expr = self.parse_expression(text)
        except Exception:
            return []
        return sorted(expr.free_symbols, key=str)


class SolveResult(TypedDict, total=False):
    success: bool
    solution: Any
    error: Optional[str]
    type: str
    formatted: str
    steps: str
    engine: str
    elapsed: float
    verified: Optional[bool]


class MathSolver:
    def __init__(self, core: VladikCore):
        self.core = core

    def solve(self, problem: str, problem_type: str = 'auto',
              complex_mode: bool = False,
              target_var: Optional[str] = None,
              show_steps: bool = True) -> SolveResult:
        t0 = time.perf_counter()
        problem = problem.strip()
        if not problem:
            return self._err("Пустая задача", problem_type, t0)
        if problem_type == 'auto':
            problem_type = self._detect_type(problem)

        try:
            if problem_type == 'ode':
                result = self._solve_ode(problem, show_steps)
            elif problem_type == 'system':
                result = self._solve_system(problem, complex_mode, show_steps)
            elif problem_type == 'inequality':
                result = self._solve_inequality(problem)
            else:
                result = self._solve_equation(problem, complex_mode,
                                              target_var, show_steps)
        except TimeoutError_ as e:
            return self._err(str(e), problem_type, t0)
        except ParseError as e:
            return self._err(str(e), problem_type, t0)
        except Exception as e:
            log.exception("solve error")
            return self._err(f"Внутренняя ошибка: {e}", problem_type, t0)

        if result.get('success') and result.get('solution') is not None:
            try:
                result['verified'] = self._verify(problem, problem_type,
                                                  result['solution'])
            except Exception:
                result['verified'] = None

        result['elapsed'] = time.perf_counter() - t0
        result.setdefault('engine', 'SymPy')
        result.setdefault('type', problem_type)
        return result

    @staticmethod
    def _detect_type(problem: str) -> str:
        s = problem.lower()
        if re.search(r"d\s*\^?\s*\d*\s*y\s*/\s*d\s*x", s):
            return 'ode'
        if re.search(r"\bd\s*y\s*/\s*d\s*x", s):
            return 'ode'
        if re.search(r"\by\s*'", s):
            return 'ode'
        if ';' in problem or '\n' in problem:
            return 'system'
        if any(op in s for op in ['<', '>', '≤', '≥', '<=', '>=']):
            return 'inequality'
        return 'equation'

    def _solve_equation(self, problem: str, complex_mode: bool,
                        target_var: Optional[str] = None,
                        show_steps: bool = True) -> SolveResult:
        eq_obj, var = self._parse_equation(problem, target_var)
        with timeout(SYMPY_TIMEOUT):
            solutions = sp.solve(eq_obj, var)

        if not solutions:
            return {'success': True, 'solution': [],
                    'type': 'equation', 'formatted': 'Нет решений'}

        filtered = []
        for sol in solutions:
            try:
                if sol.is_infinite:
                    continue
            except Exception:
                pass
            if complex_mode:
                filtered.append(sol)
            else:
                try:
                    if sol.is_real:
                        filtered.append(sol)
                    elif sol.is_real is None:
                        filtered.append(sol)
                except Exception:
                    filtered.append(sol)

        if not filtered:
            return {'success': True, 'solution': [],
                    'type': 'equation',
                    'formatted': 'Нет действительных решений' +
                                 ('' if complex_mode
                                  else ' (попробуйте режим комплексных чисел)')}

        parts = [f"{var} = {self._fmt_sympy(s)}" for s in filtered]
        result = {'success': True, 'solution': filtered,
                  'type': 'equation', 'formatted': '\n'.join(parts)}

        if show_steps:
            result['steps'] = self._make_steps_equation(eq_obj, var,
                                                        filtered, complex_mode)
        return result

    def _make_steps_equation(self, eq_obj, var, solutions, complex_mode) -> str:
        lines = [f"1. Уравнение: {self._fmt_sympy(eq_obj)}"]
        try:
            expanded = sp.expand(eq_obj.lhs - eq_obj.rhs)
            if expanded != (eq_obj.lhs - eq_obj.rhs):
                lines.append(f"2. Приведение к F=0: {self._fmt_sympy(expanded)} = 0")
            poly = sp.Poly(expanded, var) if expanded.is_polynomial(var) else None
            if poly is not None:
                lines.append(f"3. Степень полинома: {poly.degree()}")
                try:
                    factored = sp.factor(expanded)
                    if factored != expanded:
                        lines.append(f"4. Факторизация: {self._fmt_sympy(factored)} = 0")
                except Exception:
                    pass
                try:
                    disc = sp.discriminant(expanded, var)
                    lines.append(f"5. Дискриминант: {self._fmt_sympy(disc)}")
                except Exception:
                    pass
        except Exception:
            pass
        lines.append(f"6. Найдено решений: {len(solutions)}")
        return '\n'.join(lines)

    def _solve_system(self, problem: str, complex_mode: bool,
                      show_steps: bool = True) -> SolveResult:
        parts = [p.strip() for p in re.split(r'[;\n]+', problem) if p.strip()]
        if len(parts) < 2:
            return self._err("Нужно минимум 2 уравнения через ';'", 'system', 0.0)

        eqs, syms = [], set()
        for part in parts:
            eq_obj, _ = self._parse_equation(part)
            eqs.append(eq_obj)
            syms.update(eq_obj.free_symbols)

        vars_sorted = sorted(syms, key=str)
        if not vars_sorted:
            return self._err("Нет неизвестных", 'system', 0.0)

        with timeout(SYMPY_TIMEOUT):
            sols = sp.solve(eqs, vars_sorted, dict=True)

        if not sols:
            return {'success': True, 'solution': [],
                    'type': 'system', 'formatted': 'Система не имеет решений'}

        if not complex_mode:
            real_sols = [d for d in sols
                         if all(self._is_real(v) for v in d.values())]
            if real_sols:
                sols = real_sols

        lines = [', '.join(f"{v} = {self._fmt_sympy(d[v])}"
                           for v in vars_sorted if v in d) for d in sols]

        result = {'success': True, 'solution': sols, 'type': 'system',
                  'formatted': '\n'.join(lines)}
        if show_steps:
            result['steps'] = (
                f"1. Уравнений: {len(eqs)}\n"
                f"2. Неизвестных: {', '.join(map(str, vars_sorted))}\n"
                f"3. Решений: {len(sols)}"
            )
        return result

    @staticmethod
    def _is_real(v) -> bool:
        try:
            return bool(v.is_real)
        except Exception:
            return True

    def _solve_inequality(self, problem: str) -> SolveResult:
        op_map = [('<=', '<='), ('>=', '>='), ('≤', '<='), ('≥', '>='),
                  ('<', '<'), ('>', '>')]
        op, left, right = None, None, None
        for sym, canon in op_map:
            if sym in problem:
                op = canon
                left, right = problem.split(sym, 1)
                break
        if op is None:
            return self._err("Неизвестный оператор", 'inequality', 0.0)

        le = self.core.parse_expression(left)
        re_ = self.core.parse_expression(right)
        var = self._pick_var(le, re_)
        rel = {'<': sp.Lt, '<=': sp.Le, '>': sp.Gt, '>=': sp.Ge}[op]
        ineq = rel(le, re_)
        with timeout(SYMPY_TIMEOUT):
            sol_set = sp.solveset(ineq, var, domain=sp.S.Reals)
        return {'success': True, 'solution': sol_set, 'type': 'inequality',
                'formatted': f"Решение: {self._fmt_sympy(sol_set)}"}

    @staticmethod
    def _count_derivatives_in_part(s: str) -> int:
        max_order = 0
        for m in re.finditer(r"\by('+)", s):
            n = len(m.group(1))
            max_order = max(max_order, n)
        if re.search(r"\bd\s*y\s*/\s*d\s*x\b", s):
            max_order = max(max_order, 1)
        for m in re.finditer(r"\bd\s*\^?\s*(\d+)\s*y\s*/\s*d\s*x(?:\s*\^?\s*(\d+))?", s):
            n1 = int(m.group(1))
            max_order = max(max_order, n1)
        return max_order

    @staticmethod
    def _normalize_ode(part: str) -> str:
        s = part.strip()

        def _repl_d_pow(m):
            n = int(m.group(1))
            if n == 1:
                return 'Derivative(y(x), x)'
            return f'Derivative(y(x), x, {n})'

        s = re.sub(
            r"\bd\s*\^\s*(\d+)\s*y\s*/\s*d\s*x\s*\^?\s*(?:\d+)?",
            _repl_d_pow, s
        )

        def _repl_d_num(m):
            n = int(m.group(1))
            if n == 1:
                return 'Derivative(y(x), x)'
            return f'Derivative(y(x), x, {n})'

        s = re.sub(
            r"\bd\s*(\d+)\s*y\s*/\s*d\s*x\s*\d*",
            _repl_d_num, s
        )

        s = re.sub(
            r"\bd\s*y\s*/\s*d\s*x\b",
            'Derivative(y(x), x)', s
        )

        max_apos = 0
        for m in re.finditer(r"\by('+)", s):
            n = len(m.group(1))
            if n > max_apos:
                max_apos = n

        for n in range(max_apos, 0, -1):
            apos_str = "'" * n
            pattern = r"\by" + re.escape(apos_str) + r"(?!')"
            replacement = ('Derivative(y(x), x)' if n == 1
                           else f'Derivative(y(x), x, {n})')
            s = re.sub(pattern, replacement, s)

        s = re.sub(r'\by\b(?!\()', 'y(x)', s)
        s = re.sub(r'\bln\b', 'log', s)
        return s

    def _solve_ode(self, problem: str, show_steps: bool = True) -> SolveResult:
        x = self.core.get_symbol('x')
        func = sp.Function('y')(x)
        local = dict(self.core.symbols)
        local['y'] = sp.Function('y')
        local['Derivative'] = sp.Derivative

        def _parse_part(part: str) -> sp.Expr:
            normalized = self._normalize_ode(part)
            log.info("ODE normal: %r -> %r", part, normalized)
            if _PARSER_OK:
                return parse_expr(normalized, local_dict=local,
                                  transformations=_TRANSFORMS, evaluate=True)
            return sp.sympify(normalized, locals=local)

        try:
            if '=' in problem:
                left, right = problem.split('=', 1)
                ode_eq = sp.Eq(_parse_part(left), _parse_part(right))
            else:
                ode_eq = sp.Eq(_parse_part(problem), 0)
        except Exception as e:
            return self._err(f"Ошибка разбора ДУ: {e}", 'ode', 0.0)

        order = self._count_derivatives_in_part(problem)

        try:
            with timeout(SYMPY_TIMEOUT):
                solution = sp.dsolve(ode_eq, func)
        except TimeoutError_ as e:
            return self._err(str(e), 'ode', 0.0)
        except Exception as e:
            return self._err(f"Ошибка решения ДУ: {e}", 'ode', 0.0)

        if solution is None:
            return {'success': True, 'solution': None, 'type': 'ode',
                    'formatted': 'Решение не найдено'}

        verified = None
        try:
            chk = sp.checkodesol(ode_eq, solution)
            verified = bool(chk[0]) if isinstance(chk, tuple) else None
        except Exception:
            pass

        result = {'success': True, 'solution': solution, 'type': 'ode',
                  'formatted': self._fmt_sympy(solution),
                  'verified': verified}
        if show_steps:
            result['steps'] = (
                f"1. Уравнение: {self._fmt_sympy(ode_eq)}\n"
                f"2. Тип: ОДУ (порядок {order})\n"
                f"3. Метод: dsolve\n"
                f"4. Проверка: "
                f"{'OK' if verified else '—' if verified is None else 'FAIL'}"
            )
        return result

    def _parse_equation(self, text: str, target_var: Optional[str] = None):
        text = text.strip()
        if '=' in text:
            l, r = text.split('=', 1)
            eq = sp.Eq(self.core.parse_expression(l), self.core.parse_expression(r))
        else:
            eq = sp.Eq(self.core.parse_expression(text), 0)

        if target_var:
            var = self.core.get_symbol(target_var)
        else:
            var = self._pick_var(eq.lhs, eq.rhs)
        return eq, var

    @staticmethod
    def _pick_var(*exprs) -> sp.Symbol:
        syms = set()
        for e in exprs:
            if e is not None:
                syms.update(getattr(e, 'free_symbols', set()))
        if not syms:
            return sp.Symbol('x')
        for pref in ('x', 'y', 'z', 't'):
            for s in syms:
                if str(s) == pref:
                    return s
        return sorted(syms, key=str)[0]

    @staticmethod
    def _fmt_sympy(x) -> str:
        try:
            return clean_output(sp.sstr(x, order='none'))
        except Exception:
            return clean_output(str(x))

    def _verify(self, problem: str, ptype: str, solution) -> Optional[bool]:
        try:
            if ptype == 'equation':
                eq_obj, var = self._parse_equation(problem)
                sols = solution if isinstance(solution, list) else [solution]
                for s in sols:
                    try:
                        val = eq_obj.subs(var, s)
                        diff = sp.simplify(val.lhs - val.rhs)
                        diff_c = complex(diff.evalf())
                        if abs(diff_c) > 1e-6:
                            return False
                    except Exception:
                        return None
                return True
            if ptype == 'system':
                parts = [p.strip() for p in re.split(r'[;\n]+', problem) if p.strip()]
                eqs = [self._parse_equation(p)[0] for p in parts]
                sols = solution if isinstance(solution, list) else [solution]
                for d in sols:
                    for eq in eqs:
                        try:
                            diff = sp.simplify((eq.lhs - eq.rhs).subs(d))
                            diff_c = complex(diff.evalf())
                            if abs(diff_c) > 1e-6:
                                return False
                        except Exception:
                            return None
                return True
        except Exception:
            return None
        return None

    @staticmethod
    def _err(msg: str, ptype: str, t0: float) -> SolveResult:
        return {'success': False, 'solution': None, 'error': msg,
                'type': ptype, 'formatted': msg, 'engine': 'SymPy',
                'elapsed': time.perf_counter() - t0}


class AdvancedMath:
    def __init__(self, core: VladikCore):
        self.core = core

    def derivative(self, expr_str: str, var: str = 'x', order: int = 1) -> str:
        expr = self.core.parse_expression(expr_str)
        v = self.core.get_symbol(var)
        return sp.sstr(sp.diff(expr, v, order))

    def integral(self, expr_str: str, var: str = 'x',
                 a: Optional[float] = None, b: Optional[float] = None,
                 complex_mode: bool = False) -> str:
        expr = self.core.parse_expression(expr_str)
        v = self.core.get_symbol(var)
        if a is None or b is None:
            res = sp.integrate(expr, v)
            return f"{sp.sstr(res)} + C"
        res = sp.integrate(expr, (v, a, b))
        return sp.sstr(res)

    def limit(self, expr_str: str, var: str = 'x',
              point: str = '0', direction: str = '+-') -> str:
        expr = self.core.parse_expression(expr_str)
        v = self.core.get_symbol(var)
        pt = sp.oo if point == 'oo' else (-sp.oo if point == '-oo'
                                          else self.core.parse_expression(point))
        d = {'+': '+', '-': '-', '+-': '+-'}.get(direction, '+-')
        return sp.sstr(sp.limit(expr, v, pt, dir=d))

    def series(self, expr_str: str, var: str = 'x',
               point: str = '0', order: int = 6) -> str:
        expr = self.core.parse_expression(expr_str)
        v = self.core.get_symbol(var)
        pt = self.core.parse_expression(point)
        return sp.sstr(sp.series(expr, v, pt, order))

    def simplify_expr(self, expr_str: str) -> str:
        return sp.sstr(sp.simplify(self.core.parse_expression(expr_str)))

    def expand_expr(self, expr_str: str) -> str:
        return sp.sstr(sp.expand(self.core.parse_expression(expr_str)))

    def factor_expr(self, expr_str: str) -> str:
        return sp.sstr(sp.factor(self.core.parse_expression(expr_str)))

    def fourier_series(self, expr_str: str, var: str = 'x',
                       period="2*pi", n_terms: int = 5) -> str:
        expr = self.core.parse_expression(expr_str)
        v = self.core.get_symbol(var)

        if isinstance(period, str):
            T = self.core.parse_expression(period)
        elif isinstance(period, (int, float)):
            T = sp.nsimplify(period)
        else:
            T = period

        if T == 0:
            raise ValueError("Период не может быть нулём")

        half = T / 2
        try:
            a0_raw = sp.integrate(expr, (v, -half, half))
        except Exception as e:
            raise ValueError(f"Не удалось вычислить a0: {e}")

        try:
            a0 = sp.expand(a0_raw) * (2 / T)
        except Exception:
            a0 = a0_raw * (2 / T)

        lines = [
            f"Ряд Фурье на периоде T = {sp.sstr(T)}:",
            "",
            "  f(x) ≈ a0/2 + Σ [an·cos(2πnx/T) + bn·sin(2πnx/T)]",
            "",
            f"  a0 = {sp.sstr(a0)}",
            "",
        ]

        a_list, b_list = [], []
        for n in range(1, n_terms + 1):
            omega = 2 * sp.pi * n / T
            try:
                an_raw = sp.integrate(expr * sp.cos(omega * v), (v, -half, half))
                an = sp.expand(an_raw) * (2 / T)
                try:
                    an = sp.trigsimp(an)
                except Exception:
                    pass
            except Exception as e:
                log.warning("a%d: %s", n, e)
                an = sp.S.Zero

            try:
                bn_raw = sp.integrate(expr * sp.sin(omega * v), (v, -half, half))
                bn = sp.expand(bn_raw) * (2 / T)
                try:
                    bn = sp.trigsimp(bn)
                except Exception:
                    pass
            except Exception as e:
                log.warning("b%d: %s", n, e)
                bn = sp.S.Zero

            a_list.append(an)
            b_list.append(bn)
            lines.append(f"  n = {n}:  a{n} = {sp.sstr(an)},  b{n} = {sp.sstr(bn)}")

        partial = a0 / 2
        for n, (an, bn) in enumerate(zip(a_list, b_list), start=1):
            omega = 2 * sp.pi * n / T
            partial += an * sp.cos(omega * v) + bn * sp.sin(omega * v)

        lines.append("")
        lines.append(f"  Частичная сумма (N = {n_terms}):")
        lines.append(f"    S_{n_terms}(x) = {sp.sstr(partial)}")
        return '\n'.join(lines)

    def solve_minimize(self, expr_str: str, var: str = 'x',
                       a: float = -10, b: float = 10) -> str:
        if not _SCIPY_OK:
            return "SciPy не установлен"
        expr = self.core.parse_expression(expr_str)
        v = self.core.get_symbol(var)
        f = sp.lambdify(v, expr, modules=['numpy'])

        def fn(x):
            try:
                val = float(f(x))
                return val if np.isfinite(val) else 1e10
            except Exception:
                return 1e10

        res = scipy_optimize.minimize_scalar(fn, bounds=(a, b), method='bounded')
        return f"Минимум: x = {res.x:.6g}, f(x) = {res.fun:.6g}"

    def solve_maximize(self, expr_str: str, var: str = 'x',
                       a: float = -10, b: float = 10) -> str:
        if not _SCIPY_OK:
            return "SciPy не установлен"
        expr = self.core.parse_expression(expr_str)
        v = self.core.get_symbol(var)
        f = sp.lambdify(v, expr, modules=['numpy'])

        def fn(x):
            try:
                val = float(f(x))
                return -val if np.isfinite(val) else 1e10
            except Exception:
                return 1e10

        res = scipy_optimize.minimize_scalar(fn, bounds=(a, b), method='bounded')
        return f"Максимум: x = {res.x:.6g}, f(x) = {-res.fun:.6g}"

    def matrix_from_str(self, s: str) -> sp.Matrix:
        rows = re.findall(r'\[([^\[\]]+)\]', s)
        data = []
        for row in rows:
            data.append([self.core.parse_expression(x.strip())
                         for x in row.split(',')])
        if not data:
            raise ValueError("Не удалось распарсить матрицу")
        lengths = {len(row) for row in data}
        if len(lengths) > 1:
            raise ValueError(f"Строки матрицы разной длины: {sorted(lengths)}")
        return sp.Matrix(data)

    def matrix_ops(self, A_str: str, B_str: Optional[str] = None) -> Dict[str, str]:
        A = self.matrix_from_str(A_str)
        out = {
            'Матрица A': sp.sstr(A),
            'Размер': f"{A.rows}×{A.cols}",
            'Определитель': sp.sstr(A.det()),
            'Ранг': str(A.rank()),
            'Транспонированная': sp.sstr(A.T),
        }
        if A.is_square:
            try:
                out['Обратная'] = sp.sstr(A.inv())
            except Exception:
                out['Обратная'] = "не существует (det = 0)"
            try:
                ev = A.eigenvals()
                out['Собственные значения'] = ', '.join(
                    f"{k}: кратность {v}" for k, v in ev.items())
            except Exception:
                pass
        if B_str:
            B = self.matrix_from_str(B_str)
            if A.shape != B.shape:
                out['A + B'] = f"размеры не совпадают: {A.shape} vs {B.shape}"
            else:
                out['A + B'] = sp.sstr(A + B)
            try:
                out['A * B'] = sp.sstr(A * B)
            except Exception as e:
                out['A * B'] = f"ошибка: {e}"
        return out


@dataclass
class PlotConfig:
    x_min: float = -10.0
    x_max: float = 10.0
    y_min: float = -5.0
    y_max: float = 5.0
    n_points: int = DEFAULT_POINTS_2D


class PlotManager:
    def __init__(self, container: tk.Frame, theme: Dict[str, str]):
        self.container = container
        self.theme = theme
        self.figure: Optional[Figure] = None
        self.canvas: Optional[FigureCanvasTkAgg] = None
        self.axes = None
        self.toolbar = None
        self.is_3d = False
        self.is_rotating = False
        self.rotation_angle = 0
        self._rotation_job = None
        self._anim_data = None
        self._anim_job = None
        self.is_animating = False
        self._resize_job = None
        self._configure_bind_id = None
        self._initial_limits: Optional[Tuple[float, float, float, float]] = None
        self._pan_start = None
        self._mouse_cids: List[int] = []

    def set_theme(self, theme: Dict[str, str]):
        self.theme = theme

    def clear(self):
        self.stop_animation()
        if self._configure_bind_id is not None:
            try:
                self.container.unbind('<Configure>', self._configure_bind_id)
            except Exception:
                pass
            self._configure_bind_id = None
        if self._resize_job is not None:
            try:
                self.container.after_cancel(self._resize_job)
            except Exception:
                pass
            self._resize_job = None
        for w in self.container.winfo_children():
            w.destroy()
        self.figure = None
        self.canvas = None
        self.axes = None
        self.toolbar = None
        self.is_3d = False
        self.is_rotating = False
        self._anim_data = None
        self._initial_limits = None
        self._pan_start = None
        self._mouse_cids = []
        if self._rotation_job:
            try:
                self.container.after_cancel(self._rotation_job)
            except Exception:
                pass
            self._rotation_job = None

    def _new_figure(self) -> Figure:
        fig = Figure(dpi=100, constrained_layout=False)
        fig.patch.set_facecolor(self.theme['bg'])
        return fig

    def _finalize(self, fig: Figure):
        canvas = FigureCanvasTkAgg(fig, self.container)
        widget = canvas.get_tk_widget()
        widget.configure(highlightthickness=0, bd=0)
        widget.pack(fill=tk.BOTH, expand=True, padx=2, pady=2)

        self.figure = fig
        self.canvas = canvas
        self.toolbar = None

        self.container.update_idletasks()
        self._fit_figure_to_container()
        self.canvas.draw()

        self._configure_bind_id = self.container.bind(
            '<Configure>', self._on_container_configure, add='+'
        )
        self._bind_interaction(canvas)

    def _on_container_configure(self, event=None):
        if self._resize_job is not None:
            try:
                self.container.after_cancel(self._resize_job)
            except Exception:
                pass
        self._resize_job = self.container.after(80, self._fit_figure_to_container)

    def _fit_figure_to_container(self):
        self._resize_job = None
        if self.figure is None or self.canvas is None:
            return
        try:
            w = self.container.winfo_width()
            h = self.container.winfo_height()
            if w <= 1 or h <= 1:
                self._resize_job = self.container.after(80, self._fit_figure_to_container)
                return
            dpi = self.figure.get_dpi() or 100
            new_w_in = max(2.0, w / dpi)
            new_h_in = max(2.0, h / dpi)
            cur_w, cur_h = self.figure.get_size_inches()
            if abs(cur_w - new_w_in) > 0.1 or abs(cur_h - new_h_in) > 0.1:
                self.figure.set_size_inches(new_w_in, new_h_in, forward=False)
                self.canvas.draw_idle()
        except Exception as e:
            log.warning("_fit_figure_to_container: %s", e)

    def _bind_interaction(self, canvas):
        """Зум колесом, панорамирование ЛКМ, сброс двойным кликом."""
        if self.axes is None:
            return

        cid1 = canvas.mpl_connect('scroll_event', self._on_scroll)
        cid2 = canvas.mpl_connect('button_press_event', self._on_press)
        cid3 = canvas.mpl_connect('button_release_event', self._on_release)
        cid4 = canvas.mpl_connect('motion_notify_event', self._on_motion)
        cid5 = canvas.mpl_connect('axes_leave_event', self._on_leave)
        self._mouse_cids = [cid1, cid2, cid3, cid4, cid5]

    def _on_scroll(self, event):
        if event.inaxes is None or self.axes is None:
            return
        try:
            if self.is_3d:
                dist = getattr(self.axes, 'dist', 10)
                factor = 1.15 if event.button == 'up' else 1 / 1.15
                new_dist = max(2.0, min(dist * factor, 100.0))
                try:
                    self.axes.dist = new_dist
                except Exception:
                    pass
                self.canvas.draw_idle()
                return

            ax = event.inaxes
            xc, yc = event.xdata, event.ydata
            if xc is None or yc is None:
                return
            xl = ax.get_xlim()
            yl = ax.get_ylim()
            factor = 1.2 if event.button == 'up' else 1 / 1.2
            ax.set_xlim([xc - (xc - xl[0]) * factor, xc + (xl[1] - xc) * factor])
            ax.set_ylim([yc - (yc - yl[0]) * factor, yc + (yl[1] - yc) * factor])
            self.canvas.draw_idle()
        except Exception as e:
            log.debug("scroll: %s", e)

    def _on_press(self, event):
        if event.inaxes is None or self.axes is None:
            return
        if event.button == 1:
            try:
                if event.dblclick and not self.is_3d:
                    self._reset_view()
                    return
            except Exception:
                pass
            self._pan_start = (event.xdata, event.ydata)

    def _on_motion(self, event):
        if self._pan_start is None or event.inaxes is None or self.axes is None:
            return
        if self.is_3d:
            return
        try:
            x0, y0 = self._pan_start
            if x0 is None or y0 is None:
                return
            x1, y1 = event.xdata, event.ydata
            if x1 is None or y1 is None:
                return
            dx = x0 - x1
            dy = y0 - y1
            xl = self.axes.get_xlim()
            yl = self.axes.get_ylim()
            self.axes.set_xlim(xl[0] + dx, xl[1] + dx)
            self.axes.set_ylim(yl[0] + dy, yl[1] + dy)
            self.canvas.draw_idle()
        except Exception as e:
            log.debug("motion: %s", e)

    def _on_release(self, event):
        self._pan_start = None

    def _on_leave(self, event):
        self._pan_start = None

    def _reset_view(self):
        if self._initial_limits is None or self.axes is None:
            return
        try:
            x0, x1, y0, y1 = self._initial_limits
            self.axes.set_xlim(x0, x1)
            self.axes.set_ylim(y0, y1)
            self.canvas.draw_idle()
        except Exception:
            pass

    @staticmethod
    def _break_lines(x, y, threshold_factor=50.0):
        if len(y) < 3:
            return y
        y_new = y.copy()
        dy = np.abs(np.diff(y))
        finite_dy = dy[np.isfinite(dy)]
        if len(finite_dy) == 0:
            return y_new
        med = np.median(finite_dy)
        if med <= 0 or not np.isfinite(med):
            return y_new
        threshold = threshold_factor * med
        jumps = dy > threshold
        refined_jumps = np.zeros_like(jumps)
        for i in np.where(jumps)[0]:
            left_val = y[i] if i < len(y) else np.nan
            right_val = y[i + 1] if i + 1 < len(y) else np.nan
            if not (np.isfinite(left_val) and np.isfinite(right_val)):
                continue
            nb_left = dy[i - 1] if i > 0 else np.inf
            nb_right = dy[i + 1] if i + 1 < len(dy) else np.inf
            if (nb_left < threshold / 5) or (nb_right < threshold / 5):
                refined_jumps[i] = True
        y_new[1:][refined_jumps] = np.nan
        return y_new

    @staticmethod
    def _clip_y_limits(ax, y_data, y_min=None, y_max=None):
        try:
            if y_min is not None and y_max is not None and y_min != y_max:
                ax.set_ylim(y_min, y_max)
                return
            arr = np.asarray(y_data, dtype=np.float64).ravel()
            arr = arr[np.isfinite(arr)]
            if len(arr) < 10:
                return
            p1, p99 = np.percentile(arr, [1, 99])
            span = p99 - p1
            if span <= 0 or not np.isfinite(span):
                return
            pad = 0.15 * span
            lo = p1 - pad
            hi = p99 + pad
            if abs(lo) > MAX_ABS_VALUE or abs(hi) > MAX_ABS_VALUE:
                return
            ax.set_ylim(lo, hi)
        except Exception as e:
            log.warning("clip_y_limits: %s", e)

    @staticmethod
    def _has_param_t(core: VladikCore, expr_str: str) -> bool:
        try:
            expr = core.parse_expression(expr_str)
            t = core.get_symbol('t')
            return expr.has(t)
        except Exception:
            return False

    def plot_2d(self, functions: List[str], cfg: PlotConfig, core: VladikCore,
                t_start: float = 0.0, t_end: float = 2 * np.pi,
                n_frames: int = 120, interval_ms: int = 40):
        self.clear()
        fig = self._new_figure()
        ax = fig.add_subplot(111)
        ax.set_facecolor(self.theme['bg'])

        x_vals = np.linspace(cfg.x_min, cfg.x_max, 800)
        t_sym = core.get_symbol('t')
        x_sym = core.get_symbol('x')
        t_values = np.linspace(t_start, t_end, n_frames)

        anim_curves = []
        any_plotted = False
        all_y_data = []

        for i, fn in enumerate(functions):
            color = PLOT_COLORS[i % len(PLOT_COLORS)]
            has_t = self._has_param_t(core, fn)
            short_label = truncate_middle(fn, MAX_FUNC_LABEL_LEN)

            if has_t:
                try:
                    expr = core.parse_expression(fn)
                    f = sp.lambdify((x_sym, t_sym), expr, modules=['numpy'])
                    y0 = f(x_vals, t_values[0])
                    if np.iscomplexobj(y0):
                        y0 = np.real(y0)
                    y0 = np.asarray(y0, dtype=np.float64)
                    with np.errstate(invalid='ignore', over='ignore'):
                        y0 = np.where(~np.isfinite(y0), np.nan, y0)
                        y0 = self._break_lines(x_vals, y0)
                    line, = ax.plot(x_vals, y0, color=color,
                                    linewidth=2.0, label=short_label)
                    anim_curves.append((fn, f, line, color))
                    any_plotted = True
                    all_y_data.append(y0)
                except Exception as e:
                    log.warning("anim plot %s: %s", fn, e)
            else:
                try:
                    xv, yv = core.compute_values(fn, 'x',
                                                 cfg.x_min, cfg.x_max, cfg.n_points)
                    yv = self._break_lines(xv, yv)
                    ax.plot(xv, yv, color=color, linewidth=2.0, label=short_label)
                    any_plotted = True
                    all_y_data.append(yv)
                except Exception as e:
                    log.warning("plot %s: %s", fn, e)

        if not any_plotted:
            raise ValueError("Не удалось построить ни одну функцию")

        ax.spines['left'].set_position(('outward', 8))
        ax.spines['bottom'].set_position(('outward', 8))
        ax.spines['right'].set_color('none')
        ax.spines['top'].set_color('none')
        ax.grid(True, alpha=0.15, color=self.theme['grid'], linestyle='--')
        ax.set_xlabel('x', color=self.theme['fg_secondary'], fontsize=9)
        ax.set_ylabel('f(x)', color=self.theme['fg_secondary'], fontsize=9)
        title = ax.set_title('Графики функций', color=self.theme['fg'], fontsize=10)
        ax.tick_params(colors=self.theme['fg_secondary'], labelsize=8)
        ax.set_xlim(cfg.x_min, cfg.x_max)

        merged = np.concatenate([np.asarray(y).ravel() for y in all_y_data]) \
            if all_y_data else np.array([])
        self._clip_y_limits(ax, merged, cfg.y_min, cfg.y_max)

        if len(functions) > 1:
            ax.legend(facecolor=self.theme['bg_tertiary'],
                      edgecolor=self.theme['border'],
                      labelcolor=self.theme['fg'],
                      loc='best', fontsize=8)

        self.axes = ax
        self.is_3d = False

        xl = ax.get_xlim()
        yl = ax.get_ylim()
        self._initial_limits = (xl[0], xl[1], yl[0], yl[1])

        if anim_curves:
            self._anim_data = {
                'x_vals': x_vals, 't_values': t_values, 'curves': anim_curves,
                'title': title, 'frame': 0, 'n_frames': n_frames,
                'interval_ms': interval_ms, 'is_3d': False, 'has_anim': True,
                'y_min': cfg.y_min, 'y_max': cfg.y_max,
            }
        else:
            self._anim_data = {'has_anim': False}

        self._finalize(fig)

    def plot_3d(self, functions: List[str], cfg: PlotConfig, core: VladikCore,
                t_start: float = 0.0, t_end: float = 2 * np.pi,
                n_frames: int = 60, interval_ms: int = 60):
        self.clear()
        fig = self._new_figure()
        ax = fig.add_subplot(111, projection='3d')
        ax.set_facecolor(self.theme['bg'])

        fn = functions[0]
        has_t = self._has_param_t(core, fn)
        short_fn = truncate_middle(fn, MAX_FUNC_LABEL_LEN * 2)

        n_grid = 50
        x_vals = np.linspace(cfg.x_min, cfg.x_max, n_grid)
        y_vals = np.linspace(cfg.y_min, cfg.y_max, n_grid)
        X, Y = np.meshgrid(x_vals, y_vals)
        t_values = np.linspace(t_start, t_end, n_frames)

        x_sym = core.get_symbol('x')
        y_sym = core.get_symbol('y')
        t_sym = core.get_symbol('t')

        if has_t:
            try:
                expr = core.parse_expression(fn)
                f = sp.lambdify((x_sym, y_sym, t_sym), expr, modules=['numpy'])
                Z0 = f(X, Y, t_values[0])
                if np.iscomplexobj(Z0):
                    Z0 = np.real(Z0)
                Z0 = np.asarray(Z0, dtype=np.float64)
                with np.errstate(invalid='ignore'):
                    Z0 = np.where(~np.isfinite(Z0), np.nan, Z0)
                    Z0 = np.where(np.abs(Z0) > MAX_ABS_VALUE, np.nan, Z0)

                surf = ax.plot_surface(X, Y, Z0, cmap='viridis', alpha=0.9,
                                       linewidth=0, antialiased=True)
                title = ax.set_title(f'{short_fn}   t = {t_values[0]:.3f}',
                                     color=self.theme['fg'], fontsize=9)

                self._anim_data = {
                    'X': X, 'Y': Y, 't_values': t_values, 'f': f,
                    'ax': ax, 'surf': surf, 'title': title,
                    'frame': 0, 'n_frames': n_frames,
                    'interval_ms': interval_ms, 'func': short_fn,
                    'is_3d': True, 'has_anim': True,
                }
            except Exception as e:
                log.warning("3d anim: %s", e)
                raise ValueError(f"Ошибка 3D: {e}")
        else:
            X, Y, Z = core.plot_3d(fn, 'x', 'y',
                                   cfg.x_min, cfg.x_max,
                                   cfg.y_min, cfg.y_max)
            ax.plot_surface(X, Y, Z, cmap='viridis', alpha=0.9,
                            linewidth=0, antialiased=True)
            ax.set_title(short_fn, color=self.theme['fg'], fontsize=9)
            self._anim_data = {'has_anim': False}

        ax.set_xlabel('x', color=self.theme['fg_secondary'], fontsize=8)
        ax.set_ylabel('y', color=self.theme['fg_secondary'], fontsize=8)
        ax.set_zlabel('z', color=self.theme['fg_secondary'], fontsize=8)
        ax.tick_params(colors=self.theme['fg_secondary'], labelsize=7)
        ax.set_xlim(cfg.x_min, cfg.x_max)
        ax.set_ylim(cfg.y_min, cfg.y_max)

        self.axes = ax
        self.is_3d = True
        self._initial_limits = (cfg.x_min, cfg.x_max, cfg.y_min, cfg.y_max)
        self._finalize(fig)

    def _animation_step_2d(self):
        if self._anim_data is None or not self._anim_data.get('has_anim'):
            return
        if not self.is_animating:
            return
        d = self._anim_data
        d['frame'] = (d['frame'] + 1) % d['n_frames']
        t_val = d['t_values'][d['frame']]
        try:
            all_y = []
            for fn, f, line, color in d['curves']:
                yv = f(d['x_vals'], t_val)
                if np.iscomplexobj(yv):
                    yv = np.real(yv)
                yv = np.asarray(yv, dtype=np.float64)
                with np.errstate(invalid='ignore', over='ignore'):
                    yv = np.where(~np.isfinite(yv), np.nan, yv)
                    yv = np.where(np.abs(yv) > MAX_ABS_VALUE, np.nan, yv)
                yv = self._break_lines(d['x_vals'], yv)
                line.set_ydata(yv)
                all_y.append(yv)
            d['title'].set_text(f"Графики функций   t = {t_val:.3f}")
            if d.get('y_min') == d.get('y_max') and all_y:
                merged = np.concatenate([np.asarray(y).ravel() for y in all_y])
                self._clip_y_limits(self.axes, merged)
            if self.canvas:
                self.canvas.draw_idle()
        except Exception as e:
            log.warning("anim 2d step: %s", e)
        if self.is_animating:
            self._anim_job = self.container.after(
                d['interval_ms'], self._animation_step_2d
            )

    def _animation_step_3d(self):
        if self._anim_data is None or not self._anim_data.get('has_anim'):
            return
        if not self.is_animating:
            return
        d = self._anim_data
        d['frame'] = (d['frame'] + 1) % d['n_frames']
        t_val = d['t_values'][d['frame']]
        try:
            Z = d['f'](d['X'], d['Y'], t_val)
            if np.iscomplexobj(Z):
                Z = np.real(Z)
            Z = np.asarray(Z, dtype=np.float64)
            with np.errstate(invalid='ignore'):
                Z = np.where(~np.isfinite(Z), np.nan, Z)
                Z = np.where(np.abs(Z) > MAX_ABS_VALUE, np.nan, Z)
            try:
                d['surf'].remove()
            except Exception:
                pass
            d['surf'] = d['ax'].plot_surface(
                d['X'], d['Y'], Z, cmap='viridis', alpha=0.9,
                linewidth=0, antialiased=True
            )
            d['title'].set_text(f"{d['func']}   t = {t_val:.3f}")
            if self.canvas:
                self.canvas.draw_idle()
        except Exception as e:
            log.warning("anim 3d step: %s", e)
        if self.is_animating:
            self._anim_job = self.container.after(
                d['interval_ms'], self._animation_step_3d
            )

    def stop_animation(self):
        self.is_animating = False
        if self._anim_job is not None:
            try:
                self.container.after_cancel(self._anim_job)
            except Exception:
                pass
            self._anim_job = None

    def start_animation(self) -> bool:
        if self._anim_data is None or not self._anim_data.get('has_anim'):
            return False
        if self.is_animating:
            return True
        self.is_animating = True
        if self._anim_data.get('is_3d'):
            self._animation_step_3d()
        else:
            self._animation_step_2d()
        return True

    def export(self, path: str):
        if self.figure is None:
            raise ValueError("Нет графика для экспорта")
        self.figure.savefig(path, dpi=200, bbox_inches='tight',
                            facecolor=self.theme['bg'])

    def toggle_rotation(self) -> bool:
        if not self.is_3d or self.axes is None:
            return False
        self.is_rotating = not self.is_rotating
        if self.is_rotating:
            self._rotate()
        else:
            if self._rotation_job:
                try:
                    self.container.after_cancel(self._rotation_job)
                except Exception:
                    pass
                self._rotation_job = None
        return self.is_rotating

    def _rotate(self):
        if not self.is_rotating or self.axes is None:
            return
        self.rotation_angle = (self.rotation_angle + 2) % 360
        try:
            self.axes.view_init(elev=25, azim=self.rotation_angle)
            if self.canvas:
                self.canvas.draw_idle()
        except Exception:
            self.is_rotating = False
            return
        if self.is_rotating:
            self._rotation_job = self.container.after(40, self._rotate)


class ConformalMapper:
    def __init__(self, core: VladikCore):
        self.core = core

    def compile_fz(self, fz_str: str):
        z = sp.Symbol('z')
        local = dict(self.core.symbols)
        local['z'] = z

        s = fz_str.strip().replace('^', '**')
        s = re.sub(r'\bln\b', 'log', s)

        if _PARSER_OK:
            expr = parse_expr(s, local_dict=local,
                              transformations=_TRANSFORMS, evaluate=True)
        else:
            expr = sp.sympify(s, locals=local)

        f = sp.lambdify(z, expr, modules=['numpy'])
        return f, expr

    def rectangular_grid(self, x_min, x_max, y_min, y_max,
                         n_lines=11, n_points=200):
        lines = []
        for x in np.linspace(x_min, x_max, n_lines):
            y_vals = np.linspace(y_min, y_max, n_points)
            lines.append(x + 1j * y_vals)
        for y in np.linspace(y_min, y_max, n_lines):
            x_vals = np.linspace(x_min, x_max, n_points)
            lines.append(x_vals + 1j * y)
        return lines

    def polar_grid(self, r_max, n_radii=6, n_angles=12, n_points=200):
        lines = []
        for r in np.linspace(r_max / n_radii, r_max, n_radii):
            theta = np.linspace(0, 2 * np.pi, n_points)
            lines.append(r * np.exp(1j * theta))
        for theta in np.linspace(0, 2 * np.pi, n_angles, endpoint=False):
            r_vals = np.linspace(0, r_max, n_points)
            lines.append(r_vals * np.exp(1j * theta))
        return lines

    def circle_grid(self, center=0, radius=1.0, n_points=400):
        theta = np.linspace(0, 2 * np.pi, n_points)
        return [center + radius * np.exp(1j * theta)]

    def rect_outline_grid(self, x_min, x_max, y_min, y_max, n_side=100):
        bottom = np.linspace(x_min, x_max, n_side) + 1j * y_min
        right = x_max + 1j * np.linspace(y_min, y_max, n_side)
        top = np.linspace(x_max, x_min, n_side) + 1j * y_max
        left = x_min + 1j * np.linspace(y_max, y_min, n_side)
        return [np.concatenate([bottom, right, top, left, bottom[:1]])]

    def apply_mapping(self, f, lines):
        result = []
        for z in lines:
            try:
                w = f(z)
                result.append(np.asarray(w, dtype=np.complex128))
            except Exception as e:
                log.warning("mapping error: %s", e)
        return result

    def interpolate_mapping(self, f_from, f_to, lines, steps=30):
        frames = []
        for k in range(steps + 1):
            t = k / steps
            frame = []
            for z in lines:
                try:
                    w1 = np.asarray(f_from(z), dtype=np.complex128)
                    w2 = np.asarray(f_to(z), dtype=np.complex128)
                    frame.append((1 - t) * w1 + t * w2)
                except Exception:
                    frame.append(np.array([], dtype=np.complex128))
            frames.append(frame)
        return frames


def show_splash(duration_ms: int = 2500) -> Optional[tk.PhotoImage]:
    splash = tk.Tk()
    splash.overrideredirect(True)
    splash.configure(bg='#0a0a0a')
    if os.path.exists(ICON_ICO):
        try:
            splash.iconbitmap(ICON_ICO)
        except Exception:
            pass

    photo = None
    img_w, img_h = 0, 0
    img_loaded = False

    if os.path.exists(ICON_PNG):
        try:
            photo = tk.PhotoImage(file=ICON_PNG)
            img_w, img_h = photo.width(), photo.height()
            max_w, max_h = 800, 600
            if img_w > max_w or img_h > max_h:
                factor = min(max_w / img_w, max_h / img_h)
                new_w = max(1, int(img_w * factor))
                new_h = max(1, int(img_h * factor))
                photo = photo.subsample(max(1, img_w // new_w),
                                        max(1, img_h // new_h))
                img_w, img_h = photo.width(), photo.height()
            tk.Label(splash, image=photo, bg='#0a0a0a', borderwidth=0).pack()
            img_loaded = True
        except Exception as e:
            log.error("Splash image error: %s", e)

    if not img_loaded:
        img_w, img_h = 500, 300
        tk.Label(splash, text="Vladik MATEMATIK v7.2",
                 font=('Segoe UI', 22, 'bold'),
                 bg='#0a0a0a', fg='#cc0000',
                 width=30, height=8).pack()

    splash.update_idletasks()
    sw = splash.winfo_screenwidth()
    sh = splash.winfo_screenheight()
    x = max(0, (sw - img_w) // 2)
    y = max(0, (sh - img_h) // 2)
    splash.geometry(f"{img_w}x{img_h}+{x}+{y}")
    splash.update_idletasks()
    splash.lift()
    try:
        splash.attributes('-topmost', True)
    except Exception:
        pass
    splash.update()
    splash.after(duration_ms, splash.destroy)
    splash.mainloop()
    return photo


def bind_clipboard(widget):
    def _copy(event=None):
        try:
            widget.event_generate("<<Copy>>")
        except Exception:
            pass
        return "break"

    def _paste(event=None):
        try:
            widget.event_generate("<<Paste>>")
        except Exception:
            pass
        return "break"

    def _cut(event=None):
        try:
            widget.event_generate("<<Cut>>")
        except Exception:
            pass
        return "break"

    def _select_all(event=None):
        try:
            if isinstance(widget, tk.Text):
                widget.tag_add(tk.SEL, "1.0", tk.END)
                widget.mark_set(tk.INSERT, "1.0")
                widget.see(tk.INSERT)
            else:
                widget.select_range(0, tk.END)
                widget.icursor(tk.END)
        except Exception:
            pass
        return "break"

    for seq in ("<Control-c>", "<Control-C>"):
        widget.bind(seq, _copy, add="+")
    for seq in ("<Control-v>", "<Control-V>"):
        widget.bind(seq, _paste, add="+")
    for seq in ("<Control-x>", "<Control-X>"):
        widget.bind(seq, _cut, add="+")
    for seq in ("<Control-a>", "<Control-A>"):
        widget.bind(seq, _select_all, add="+")


class VladikGUI:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.config = AppConfig.load()
        self.theme = THEMES[self.config.theme]
        self.core = VladikCore()
        self.solver = MathSolver(self.core)
        self.advanced = AdvancedMath(self.core)
        self.conformal = ConformalMapper(self.core)
        self.history = History()
        self.session = Session.load()

        self._theme_widgets: List[Tuple[tk.Widget, str, str]] = []
        self._theme_buttons: List[Tuple[tk.Button, str]] = []
        self._clipboard_widgets: List[tk.Widget] = []

        self.root.title("Vladik MATEMATIK v7.2")
        self.root.geometry(f"{self.config.window_width}x{self.config.window_height}"
                           f"+{self.config.window_x}+{self.config.window_y}")
        self.root.minsize(1200, 750)
        self.root.configure(bg=self.theme['bg'])

        if os.path.exists(ICON_ICO):
            try:
                self.root.iconbitmap(ICON_ICO)
            except Exception:
                try:
                    img = tk.PhotoImage(file=ICON_PNG)
                    self.root.iconphoto(True, img)
                    self._icon_photo = img
                except Exception:
                    pass

        self._setup_fonts()
        self._build_menu()
        self._build_ui()
        self._bind_hotkeys()
        self._apply_clipboard_bindings()

        self.status_var = tk.StringVar(value="Готово")
        self.status_bar = tk.Label(self.root, textvariable=self.status_var,
                                   relief=tk.FLAT, anchor=tk.W,
                                   font=self.fonts['status'],
                                   bg=self.theme['bg'],
                                   fg=self.theme['text_secondary'])
        self.status_bar.pack(side=tk.BOTTOM, fill=tk.X, padx=8, pady=3)

        self.root.protocol("WM_DELETE_WINDOW", self.on_close)
        self._restore_session()
        self._switch_tab(self.config.last_tab)

    def _setup_fonts(self):
        self.fonts = {
            'title': ('Segoe UI', 17, 'bold'),
            'tab_active': ('Segoe UI', 11, 'bold'),
            'tab_inactive': ('Segoe UI', 11),
            'label_bold': ('Segoe UI', 11, 'bold'),
            'label': ('Segoe UI', 10),
            'button_bold': ('Segoe UI', 11, 'bold'),
            'button': ('Segoe UI', 10),
            'entry': ('Consolas', 12),
            'output': ('Consolas', 11),
            'status': ('Segoe UI', 9),
            'small': ('Segoe UI', 9),
            'menu': ('Segoe UI', 10),
        }

    def _build_menu(self):
        menubar = tk.Menu(self.root, font=self.fonts['menu'])

        file_menu = tk.Menu(menubar, tearoff=0, font=self.fonts['menu'])
        file_menu.add_command(label="Открыть задачу...", command=self._open_task)
        file_menu.add_command(label="Сохранить задачу...", command=self._save_task)
        file_menu.add_separator()
        file_menu.add_command(label="Копировать результат", command=self._copy_result)
        file_menu.add_separator()
        file_menu.add_command(label="Выход", command=self.on_close)
        menubar.add_cascade(label="Файл", menu=file_menu)

        view_menu = tk.Menu(menubar, tearoff=0, font=self.fonts['menu'])
        self.show_steps_var = tk.BooleanVar(value=self.config.show_steps)
        view_menu.add_checkbutton(label="Показывать шаги решения",
                                  variable=self.show_steps_var)
        view_menu.add_separator()
        view_menu.add_command(label="Сменить тему", command=self._toggle_theme)
        menubar.add_cascade(label="Вид", menu=view_menu)

        help_menu = tk.Menu(menubar, tearoff=0, font=self.fonts['menu'])
        help_menu.add_command(label="Справка", command=lambda: self._switch_tab('help'))
        help_menu.add_command(label="О программе", command=self._show_about)
        menubar.add_cascade(label="Справка", menu=help_menu)

        self.root.config(menu=menubar)

    def _show_about(self):
        messagebox.showinfo(
            "О программе",
            "Vladik MATEMATIK v7.2\n\n"
            "Автономный математический движок.\n"
            "Уравнения, ОДУ, системы, неравенства.\n"
            "Производные, интегралы, пределы, ряды Фурье и Тейлора.\n"
            "Матрицы, графики 2D/3D, конформные отображения.\n\n"
            "Дубна, 2026"
        )

    def _build_ui(self):
        main = tk.Frame(self.root, bg=self.theme['bg'])
        main.pack(fill=tk.BOTH, expand=True, padx=8, pady=8)
        self._register_theme(main, 'bg')

        top = tk.Frame(main, bg=self.theme['bg_secondary'], height=70)
        top.pack(fill=tk.X, pady=(0, 6))
        top.pack_propagate(False)
        self._register_theme(top, 'bg_secondary')

        title_lbl = tk.Label(top, text="Vladik MATEMATIK v7.2",
                             font=self.fonts['title'],
                             bg=self.theme['bg_secondary'],
                             fg=self.theme['accent'])
        title_lbl.pack(side=tk.RIGHT, padx=18, pady=16)
        self._register_theme(title_lbl, 'bg_secondary', 'accent')

        self.tab_buttons: Dict[str, tk.Button] = {}
        tabs = [
            ("Уравнения", "equations"),
            ("Алгебра", "calculus"),
            ("Матрицы", "matrix"),
            ("Графики", "plots"),
            ("Конформные", "conformal"),
            ("История", "history"),
            ("Справка", "help"),
        ]
        for text, name in tabs:
            btn = tk.Button(top, text=text,
                            bg=self.theme['bg_tertiary'],
                            fg=self.theme['fg_secondary'],
                            font=self.fonts['tab_inactive'],
                            relief=tk.FLAT, borderwidth=0,
                            padx=12, pady=11,
                            activebackground=self.theme['accent'],
                            activeforeground='white',
                            command=lambda n=name: self._switch_tab(n))
            btn.pack(side=tk.LEFT, padx=2)
            self.tab_buttons[name] = btn

        self.content = tk.Frame(main, bg=self.theme['bg'])
        self.content.pack(fill=tk.BOTH, expand=True)
        self._register_theme(self.content, 'bg')

        self.tabs: Dict[str, tk.Frame] = {}
        self._tab_equations()
        self._tab_calculus()
        self._tab_matrix()
        self._tab_plots()
        self._tab_conformal()
        self._tab_history()
        self._tab_help()

    def _register_theme(self, widget: tk.Widget, bg_key: str, fg_key: str = None):
        self._theme_widgets.append((widget, bg_key, fg_key))

    def _register_clipboard(self, widget):
        self._clipboard_widgets.append(widget)

    def _apply_clipboard_bindings(self):
        for widget in self._clipboard_widgets:
            try:
                bind_clipboard(widget)
            except Exception as e:
                log.warning("bind_clipboard: %s", e)

    def _new_tab(self, name: str) -> tk.Frame:
        f = tk.Frame(self.content, bg=self.theme['bg_secondary'])
        self._register_theme(f, 'bg_secondary')
        self.tabs[name] = f
        return f

    def _switch_tab(self, name: str):
        if name not in self.tabs:
            name = 'equations'
        for _, fr in self.tabs.items():
            fr.pack_forget()
        self.tabs[name].pack(fill=tk.BOTH, expand=True, padx=4, pady=4)
        self.config.last_tab = name
        for n, btn in self.tab_buttons.items():
            if n == name:
                btn.config(bg=self.theme['accent'], fg='white',
                           font=self.fonts['tab_active'])
            else:
                btn.config(bg=self.theme['bg_tertiary'],
                           fg=self.theme['fg_secondary'],
                           font=self.fonts['tab_inactive'])

    def _tab_equations(self):
        f = self._new_tab('equations')

        header = tk.Frame(f, bg=self.theme['bg_secondary'])
        header.pack(fill=tk.X, padx=10, pady=8)
        self._register_theme(header, 'bg_secondary')

        h_lbl = tk.Label(header,
                         text="Уравнения · системы · неравенства · ОДУ",
                         font=self.fonts['label_bold'],
                         bg=self.theme['bg_secondary'],
                         fg=self.theme['accent_light'])
        h_lbl.pack(side=tk.LEFT)
        self._register_theme(h_lbl, 'bg_secondary', 'accent_light')

        self.complex_var = tk.BooleanVar(value=self.config.complex_mode)
        cb = tk.Checkbutton(header, text="Режим комплексных чисел",
                            variable=self.complex_var,
                            bg=self.theme['bg_secondary'],
                            fg=self.theme['fg_secondary'],
                            selectcolor=self.theme['bg_tertiary'],
                            activebackground=self.theme['bg_secondary'],
                            font=self.fonts['small'])
        cb.pack(side=tk.RIGHT, padx=8)
        self._register_theme(cb, 'bg_secondary', 'fg_secondary')

        var_row = tk.Frame(f, bg=self.theme['bg_secondary'])
        var_row.pack(fill=tk.X, padx=12, pady=2)
        self._register_theme(var_row, 'bg_secondary')

        v_lbl = tk.Label(var_row, text="Решать относительно:",
                         bg=self.theme['bg_secondary'],
                         fg=self.theme['fg_secondary'],
                         font=self.fonts['label'])
        v_lbl.pack(side=tk.LEFT)
        self._register_theme(v_lbl, 'bg_secondary', 'fg_secondary')

        self.target_var = tk.StringVar(value="auto")
        self.var_combo = ttk.Combobox(var_row, textvariable=self.target_var,
                                      width=10, font=self.fonts['entry'],
                                      values=("auto",))
        self.var_combo.pack(side=tk.LEFT, padx=6)
        self._register_clipboard(self.var_combo)

        detect_btn = self._make_button(var_row, "Обновить",
                                       self._update_var_list, padx=8, pady=3)
        detect_btn.pack(side=tk.LEFT, padx=4)

        lbl = tk.Label(f, text="Задача:",
                       bg=self.theme['bg_secondary'],
                       fg=self.theme['fg_secondary'],
                       font=self.fonts['label'])
        lbl.pack(anchor='w', padx=12)
        self._register_theme(lbl, 'bg_secondary', 'fg_secondary')

        self.eq_input = tk.Text(f, height=3,
                                bg=self.theme['input_bg'],
                                fg=self.theme['fg'],
                                font=self.fonts['entry'],
                                insertbackground=self.theme['accent'],
                                relief=tk.FLAT, padx=12, pady=8,
                                wrap=tk.WORD,
                                highlightthickness=1,
                                highlightcolor=self.theme['accent'],
                                highlightbackground=self.theme['border'])
        self.eq_input.pack(fill=tk.X, padx=12, pady=6)
        self.eq_input.insert('1.0', "x^2 - 5x + 6 = 0")
        self._register_theme(self.eq_input, 'input_bg', 'fg')
        self._register_clipboard(self.eq_input)

        btns = tk.Frame(f, bg=self.theme['bg_secondary'])
        btns.pack(fill=tk.X, padx=12, pady=4)
        self._register_theme(btns, 'bg_secondary')

        self._make_primary_button(btns, "Решить", self._solve_equation).pack(side=tk.LEFT, padx=4)
        self._make_button(btns, "Очистить", self._clear_eq_output).pack(side=tk.LEFT, padx=4)
        self._make_button(btns, "Пример", self._insert_example).pack(side=tk.LEFT, padx=4)
        self._make_button(btns, "Копировать", self._copy_result).pack(side=tk.LEFT, padx=4)

        hint = tk.Label(f,
                        text="Уравнения: x^2 - 5x + 6 = 0\n"
                             "Системы: x + y = 3; x - y = 1\n"
                             "Неравенства: x^2 - 4 < 0\n"
                             "ОДУ: y'' + y = 0 | y' - y = e^x | d^2y/dx^2 + y = 0",
                        bg=self.theme['bg_secondary'],
                        fg=self.theme['text_secondary'],
                        font=self.fonts['small'],
                        justify=tk.LEFT)
        hint.pack(anchor='w', padx=12, pady=(2, 4))
        self._register_theme(hint, 'bg_secondary', 'text_secondary')

        self.eq_output = scrolledtext.ScrolledText(f,
                                                   bg=self.theme['output_bg'],
                                                   fg=self.theme['fg'],
                                                   font=self.fonts['output'],
                                                   insertbackground=self.theme['accent'],
                                                   relief=tk.FLAT,
                                                   padx=12, pady=8,
                                                   wrap=tk.WORD,
                                                   highlightthickness=0)
        self.eq_output.pack(fill=tk.BOTH, expand=True, padx=12, pady=8)
        self._register_theme(self.eq_output, 'output_bg', 'fg')

    def _tab_calculus(self):
        f = self._new_tab('calculus')

        h = tk.Label(f,
                     text="Производные · интегралы · пределы · ряды Тейлора и Фурье · оптимизация",
                     font=self.fonts['label_bold'],
                     bg=self.theme['bg_secondary'],
                     fg=self.theme['accent_light'])
        h.pack(anchor='w', padx=12, pady=8)
        self._register_theme(h, 'bg_secondary', 'accent_light')

        row = tk.Frame(f, bg=self.theme['bg_secondary'])
        row.pack(fill=tk.X, padx=12, pady=4)
        self._register_theme(row, 'bg_secondary')

        lbl = tk.Label(row, text="f(x) =",
                       bg=self.theme['bg_secondary'],
                       fg=self.theme['fg_secondary'],
                       font=self.fonts['label'])
        lbl.pack(side=tk.LEFT)
        self._register_theme(lbl, 'bg_secondary', 'fg_secondary')

        self.calc_input = tk.Entry(row,
                                   bg=self.theme['input_bg'],
                                   fg=self.theme['fg'],
                                   font=self.fonts['entry'],
                                   insertbackground=self.theme['accent'],
                                   relief=tk.FLAT)
        self.calc_input.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=6)
        self.calc_input.insert(0, "sin(x)/x")
        self._register_theme(self.calc_input, 'input_bg', 'fg')
        self._register_clipboard(self.calc_input)

        row2 = tk.Frame(f, bg=self.theme['bg_secondary'])
        row2.pack(fill=tk.X, padx=12, pady=4)
        self._register_theme(row2, 'bg_secondary')

        params = [
            ("Переменная:", 'calc_var', 'x', 6),
            ("Порядок:", 'calc_order', '1', 5),
            ("Точка:", 'calc_point', '0', 8),
            ("a:", 'calc_a', '0', 6),
            ("b:", 'calc_b', '1', 6),
        ]
        for text, attr, default, width in params:
            lbl = tk.Label(row2, text=text,
                           bg=self.theme['bg_secondary'],
                           fg=self.theme['fg_secondary'],
                           font=self.fonts['label'])
            lbl.pack(side=tk.LEFT, padx=(6, 2))
            self._register_theme(lbl, 'bg_secondary', 'fg_secondary')

            e = tk.Entry(row2, width=width,
                         bg=self.theme['input_bg'],
                         fg=self.theme['fg'],
                         font=self.fonts['entry'],
                         insertbackground=self.theme['accent'],
                         relief=tk.FLAT)
            e.insert(0, default)
            e.pack(side=tk.LEFT, padx=2)
            setattr(self, attr, e)
            self._register_theme(e, 'input_bg', 'fg')
            self._register_clipboard(e)

        f_row = tk.Frame(f, bg=self.theme['bg_secondary'])
        f_row.pack(fill=tk.X, padx=12, pady=4)
        self._register_theme(f_row, 'bg_secondary')

        fl = tk.Label(f_row, text="Фурье: период T =",
                      bg=self.theme['bg_secondary'],
                      fg=self.theme['fg_secondary'],
                      font=self.fonts['label'])
        fl.pack(side=tk.LEFT, padx=(6, 2))
        self._register_theme(fl, 'bg_secondary', 'fg_secondary')

        self.fourier_period = tk.Entry(f_row, width=10,
                                       bg=self.theme['input_bg'],
                                       fg=self.theme['fg'],
                                       font=self.fonts['entry'],
                                       insertbackground=self.theme['accent'],
                                       relief=tk.FLAT)
        self.fourier_period.insert(0, "2*pi")
        self.fourier_period.pack(side=tk.LEFT, padx=2)
        self._register_theme(self.fourier_period, 'input_bg', 'fg')
        self._register_clipboard(self.fourier_period)

        fl2 = tk.Label(f_row, text="N членов =",
                       bg=self.theme['bg_secondary'],
                       fg=self.theme['fg_secondary'],
                       font=self.fonts['label'])
        fl2.pack(side=tk.LEFT, padx=(12, 2))
        self._register_theme(fl2, 'bg_secondary', 'fg_secondary')

        self.fourier_n = tk.Entry(f_row, width=6,
                                  bg=self.theme['input_bg'],
                                  fg=self.theme['fg'],
                                  font=self.fonts['entry'],
                                  insertbackground=self.theme['accent'],
                                  relief=tk.FLAT)
        self.fourier_n.insert(0, "5")
        self.fourier_n.pack(side=tk.LEFT, padx=2)
        self._register_theme(self.fourier_n, 'input_bg', 'fg')
        self._register_clipboard(self.fourier_n)

        actions = tk.Frame(f, bg=self.theme['bg_secondary'])
        actions.pack(fill=tk.X, padx=12, pady=6)
        self._register_theme(actions, 'bg_secondary')

        ops = [
            ("d/dx", self._op_derivative),
            ("∫ dx", self._op_integral),
            ("∫ₐᵇ dx", self._op_definite_integral),
            ("lim", self._op_limit),
            ("Тейлор", self._op_series),
            ("Фурье", self._op_fourier),
            ("Упростить", self._op_simplify),
            ("Раскрыть", self._op_expand),
            ("Факторизовать", self._op_factor),
            ("min", self._op_min),
            ("max", self._op_max),
        ]
        for text, cmd in ops:
            b = self._make_button(actions, text, cmd)
            b.pack(side=tk.LEFT, padx=3, pady=2)
            if text in ('min', 'max') and not _SCIPY_OK:
                b.config(state=tk.DISABLED)

        actions2 = tk.Frame(f, bg=self.theme['bg_secondary'])
        actions2.pack(fill=tk.X, padx=12, pady=(0, 4))
        self._register_theme(actions2, 'bg_secondary')

        self._make_button(actions2, "Очистить ввод",
                          self._clear_calc_output).pack(side=tk.LEFT, padx=3, pady=2)
        self._make_button(actions2, "Копировать",
                          self._copy_calc_output).pack(side=tk.LEFT, padx=3, pady=2)

        self.calc_output = scrolledtext.ScrolledText(f,
                                                     bg=self.theme['output_bg'],
                                                     fg=self.theme['fg'],
                                                     font=self.fonts['output'],
                                                     insertbackground=self.theme['accent'],
                                                     relief=tk.FLAT,
                                                     padx=12, pady=8,
                                                     wrap=tk.WORD,
                                                     highlightthickness=0)
        self.calc_output.pack(fill=tk.BOTH, expand=True, padx=12, pady=8)
        self._register_theme(self.calc_output, 'output_bg', 'fg')

    def _tab_matrix(self):
        f = self._new_tab('matrix')

        h = tk.Label(f,
                     text="Матрицы: определитель, обратная матрица, ранг, собственные значения",
                     font=self.fonts['label_bold'],
                     bg=self.theme['bg_secondary'],
                     fg=self.theme['accent_light'])
        h.pack(anchor='w', padx=12, pady=8)
        self._register_theme(h, 'bg_secondary', 'accent_light')

        l1 = tk.Label(f, text="Матрица A (например [[1,2],[3,4]]):",
                      bg=self.theme['bg_secondary'],
                      fg=self.theme['fg_secondary'],
                      font=self.fonts['label'])
        l1.pack(anchor='w', padx=12)
        self._register_theme(l1, 'bg_secondary', 'fg_secondary')

        self.mat_a = tk.Entry(f, bg=self.theme['input_bg'], fg=self.theme['fg'],
                              font=self.fonts['entry'],
                              insertbackground=self.theme['accent'],
                              relief=tk.FLAT)
        self.mat_a.pack(fill=tk.X, padx=12, pady=4)
        self.mat_a.insert(0, '[[1,2],[3,4]]')
        self._register_theme(self.mat_a, 'input_bg', 'fg')
        self._register_clipboard(self.mat_a)

        l2 = tk.Label(f, text="Матрица B (опционально):",
                      bg=self.theme['bg_secondary'],
                      fg=self.theme['fg_secondary'],
                      font=self.fonts['label'])
        l2.pack(anchor='w', padx=12)
        self._register_theme(l2, 'bg_secondary', 'fg_secondary')

        self.mat_b = tk.Entry(f, bg=self.theme['input_bg'], fg=self.theme['fg'],
                              font=self.fonts['entry'],
                              insertbackground=self.theme['accent'],
                              relief=tk.FLAT)
        self.mat_b.pack(fill=tk.X, padx=12, pady=4)
        self._register_theme(self.mat_b, 'input_bg', 'fg')
        self._register_clipboard(self.mat_b)

        btn_row = tk.Frame(f, bg=self.theme['bg_secondary'])
        btn_row.pack(pady=8)
        self._register_theme(btn_row, 'bg_secondary')
        self._make_primary_button(btn_row, "Вычислить", self._op_matrix).pack(side=tk.LEFT, padx=4)
        self._make_button(btn_row, "Очистить",
                          lambda: self.mat_output.delete('1.0', tk.END)).pack(side=tk.LEFT, padx=4)

        self.mat_output = scrolledtext.ScrolledText(f,
                                                    bg=self.theme['output_bg'],
                                                    fg=self.theme['fg'],
                                                    font=self.fonts['output'],
                                                    insertbackground=self.theme['accent'],
                                                    relief=tk.FLAT,
                                                    padx=12, pady=8,
                                                    wrap=tk.WORD,
                                                    highlightthickness=0)
        self.mat_output.pack(fill=tk.BOTH, expand=True, padx=12, pady=8)
        self._register_theme(self.mat_output, 'output_bg', 'fg')

    def _tab_plots(self):
        f = self._new_tab('plots')

        # PanedWindow без возможности менять левую панель
        paned = tk.PanedWindow(f, orient=tk.HORIZONTAL, bg=self.theme['bg'],
                               sashwidth=4, sashrelief='flat')
        paned.pack(fill=tk.BOTH, expand=True)
        self._register_theme(paned, 'bg')

        left = tk.Frame(paned, bg=self.theme['bg_secondary'], width=560)
        left.pack_propagate(False)
        paned.add(left, width=600, minsize=600, stretch='never')
        self._register_theme(left, 'bg_secondary')

        self.plot_container = tk.Frame(paned, bg=self.theme['bg'])
        paned.add(self.plot_container, stretch='always')
        self._register_theme(self.plot_container, 'bg')

        h = tk.Label(left, text="Настройки графиков",
                     font=self.fonts['label_bold'],
                     bg=self.theme['bg_secondary'],
                     fg=self.theme['accent_light'])
        h.pack(anchor='w', padx=12, pady=(10, 4))
        self._register_theme(h, 'bg_secondary', 'accent_light')

        rng = tk.LabelFrame(left, text="Диапазоны",
                            bg=self.theme['bg_secondary'],
                            fg=self.theme['fg_secondary'],
                            font=self.fonts['small'])
        rng.pack(fill=tk.X, padx=12, pady=3)
        self._register_theme(rng, 'bg_secondary', 'fg_secondary')

        row_rng = tk.Frame(rng, bg=self.theme['bg_secondary'])
        row_rng.pack(fill=tk.X, padx=4, pady=3)
        self._register_theme(row_rng, 'bg_secondary')

        self.range_entries: Dict[str, tk.Entry] = {}
        for i, (lbl_text, default) in enumerate([
            ("x:", str(self.config.x_min)), ("до", str(self.config.x_max)),
            ("y:", str(self.config.y_min)), ("до", str(self.config.y_max)),
        ]):
            lbl = tk.Label(row_rng, text=lbl_text,
                           bg=self.theme['bg_secondary'],
                           fg=self.theme['fg_secondary'],
                           font=self.fonts['small'])
            lbl.pack(side=tk.LEFT, padx=(4, 1))
            self._register_theme(lbl, 'bg_secondary', 'fg_secondary')

            e = tk.Entry(row_rng, width=6,
                         bg=self.theme['input_bg'],
                         fg=self.theme['fg'],
                         font=('Consolas', 10),
                         insertbackground=self.theme['accent'],
                         relief=tk.FLAT)
            e.insert(0, default)
            e.pack(side=tk.LEFT, padx=(0, 4))
            key = {0: 'x_min', 1: 'x_max', 2: 'y_min', 3: 'y_max'}[i]
            self.range_entries[key] = e
            self._register_theme(e, 'input_bg', 'fg')
            self._register_clipboard(e)

        typef = tk.LabelFrame(left, text="Тип графика",
                              bg=self.theme['bg_secondary'],
                              fg=self.theme['fg_secondary'],
                              font=self.fonts['small'])
        typef.pack(fill=tk.X, padx=12, pady=3)
        self._register_theme(typef, 'bg_secondary', 'fg_secondary')

        self.plot_type = tk.StringVar(value='2d')
        row_type = tk.Frame(typef, bg=self.theme['bg_secondary'])
        row_type.pack(fill=tk.X, padx=4, pady=2)
        self._register_theme(row_type, 'bg_secondary')

        for txt, val in [("2D: y=f(x)", '2d'), ("3D: z=f(x,y)", '3d')]:
            rb = tk.Radiobutton(row_type, text=txt, variable=self.plot_type, value=val,
                                bg=self.theme['bg_secondary'],
                                fg=self.theme['fg_secondary'],
                                selectcolor=self.theme['bg_tertiary'],
                                activebackground=self.theme['bg_secondary'],
                                font=self.fonts['small'])
            rb.pack(side=tk.LEFT, padx=4)
            self._register_theme(rb, 'bg_secondary', 'fg_secondary')

        animf = tk.LabelFrame(left, text="Анимация (функции с t)",
                              bg=self.theme['bg_secondary'],
                              fg=self.theme['fg_secondary'],
                              font=self.fonts['small'])
        animf.pack(fill=tk.X, padx=12, pady=3)
        self._register_theme(animf, 'bg_secondary', 'fg_secondary')

        row_anim = tk.Frame(animf, bg=self.theme['bg_secondary'])
        row_anim.pack(fill=tk.X, padx=4, pady=3)
        self._register_theme(row_anim, 'bg_secondary')

        self.anim_entries = {}
        for lbl_text, key, default, w in [
            ("t:", 't_min', "0", 4),
            ("до", 't_max', "10", 5),
            ("кадры", 'кадров', "120", 4),
            ("мс", 'мс/кадр', "40", 4),
        ]:
            lbl = tk.Label(row_anim, text=lbl_text,
                           bg=self.theme['bg_secondary'],
                           fg=self.theme['fg_secondary'],
                           font=self.fonts['small'])
            lbl.pack(side=tk.LEFT, padx=(4, 1))
            self._register_theme(lbl, 'bg_secondary', 'fg_secondary')
            e = tk.Entry(row_anim, width=w,
                         bg=self.theme['input_bg'],
                         fg=self.theme['fg'],
                         font=('Consolas', 10),
                         insertbackground=self.theme['accent'],
                         relief=tk.FLAT)
            e.insert(0, default)
            e.pack(side=tk.LEFT, padx=(0, 3))
            self.anim_entries[key] = e
            self._register_theme(e, 'input_bg', 'fg')
            self._register_clipboard(e)

        funcf = tk.LabelFrame(left, text="Функции (двойной клик — редактировать)",
                              bg=self.theme['bg_secondary'],
                              fg=self.theme['fg_secondary'],
                              font=self.fonts['small'])
        funcf.pack(fill=tk.BOTH, expand=True, padx=12, pady=3)
        self._register_theme(funcf, 'bg_secondary', 'fg_secondary')

        list_frame = tk.Frame(funcf, bg=self.theme['bg_secondary'])
        list_frame.pack(fill=tk.BOTH, expand=True, padx=6, pady=4)
        self._register_theme(list_frame, 'bg_secondary')

        self.func_list = tk.Listbox(list_frame,
                                    bg=self.theme['input_bg'],
                                    fg=self.theme['fg'],
                                    font=('Consolas', 11),
                                    relief=tk.FLAT, borderwidth=0,
                                    selectmode=tk.SINGLE, height=8,
                                    selectbackground=self.theme['accent'],
                                    activestyle='none')
        self.func_list.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        self._register_theme(self.func_list, 'input_bg', 'fg')

        list_scroll = tk.Scrollbar(list_frame, orient=tk.VERTICAL,
                                   command=self.func_list.yview)
        list_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.func_list.config(yscrollcommand=list_scroll.set)

        self.func_list.bind('<Double-Button-1>', lambda e: self._edit_function())

        self.functions: List[str] = []
        for f_default in ["sin(x)", "cos(x)"]:
            self.functions.append(f_default)
        self._refresh_func_list()

        addrow = tk.Frame(funcf, bg=self.theme['bg_secondary'])
        addrow.pack(fill=tk.X, padx=6, pady=3)
        self._register_theme(addrow, 'bg_secondary')

        self.new_func = ttk.Combobox(addrow,
                                     font=self.fonts['entry'],
                                     values=(
                                         "sin(x)", "cos(x)", "tan(x)",
                                         "exp(x)", "log(x)", "abs(x)", "sqrt(x)",
                                         "x^2", "1/x", "Heaviside(x)",
                                         "sign(sin(x))", "x - floor(x)",
                                         "sin(x - t)", "cos(x - t)",
                                         "exp(-(x-t)^2)", "sin(x)*cos(t)",
                                         "x^2 + y^2", "sin(x)*cos(y)",
                                         "exp(-x^2 - y^2)", "x*y",
                                         "x^2 - y^2",
                                         "sin(sqrt(x^2+y^2) - t)",
                                         "cos(x)*cos(y)*cos(t)",
                                     ))
        self.new_func.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 4))
        self.new_func.bind('<Return>', lambda e: self._add_function())
        self._register_clipboard(self.new_func)
        self._make_button(addrow, "Добавить", self._add_function,
                          padx=8, pady=2).pack(side=tk.LEFT)

        actionrow = tk.Frame(funcf, bg=self.theme['bg_secondary'])
        actionrow.pack(fill=tk.X, padx=6, pady=3)
        self._register_theme(actionrow, 'bg_secondary')
        self._make_button(actionrow, "Изменить", self._edit_function,
                          padx=8, pady=2).pack(side=tk.LEFT, padx=2)
        self._make_button(actionrow, "Удалить", self._remove_function,
                          padx=8, pady=2).pack(side=tk.LEFT, padx=2)
        self._make_button(actionrow, "Очистить", self._clear_functions,
                          padx=8, pady=2).pack(side=tk.LEFT, padx=2)

        act = tk.Frame(left, bg=self.theme['bg_secondary'])
        act.pack(fill=tk.X, padx=12, pady=6)
        self._register_theme(act, 'bg_secondary')

        row1 = tk.Frame(act, bg=self.theme['bg_secondary'])
        row1.pack(fill=tk.X, pady=2)
        self._register_theme(row1, 'bg_secondary')

        self._make_primary_button(row1, "Построить", self._plot,
                                  padx=12, pady=6).pack(side=tk.LEFT, fill=tk.X,
                                                        expand=True, padx=(0, 2))

        self.rotate_btn = self._make_button(row1, "3D",
                                            self._toggle_rotation,
                                            padx=8, pady=6)
        self.rotate_btn.pack(side=tk.LEFT, padx=(2, 0))

        row2 = tk.Frame(act, bg=self.theme['bg_secondary'])
        row2.pack(fill=tk.X, pady=2)
        self._register_theme(row2, 'bg_secondary')

        self.anim_btn = self._make_button(row2, "Анимация",
                                          self._toggle_animation,
                                          fg_color='#2ecc71',
                                          padx=8, pady=6)
        self.anim_btn.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=(0, 2))

        self._make_button(row2, "PNG", self._export_plot,
                          padx=8, pady=6).pack(side=tk.LEFT, padx=(2, 0))

        row3 = tk.Frame(act, bg=self.theme['bg_secondary'])
        row3.pack(fill=tk.X, pady=2)
        self._register_theme(row3, 'bg_secondary')

        self._make_button(row3, "Очистить график", self._clear_plot,
                          padx=8, pady=6).pack(fill=tk.X)

        self.plot_manager = PlotManager(self.plot_container, self.theme)
        self.plot_label = tk.Label(self.plot_container,
                                   text="Введите функции и нажмите 'Построить'\n"
                                        "Зум: колесо · Панорама: ЛКМ · Сброс: двойной клик",
                                   font=('Segoe UI', 12),
                                   bg=self.theme['bg'],
                                   fg=self.theme['fg_secondary'],
                                   justify=tk.CENTER)
        self.plot_label.pack(expand=True)
        self._register_theme(self.plot_label, 'bg', 'fg_secondary')

    def _tab_conformal(self):
        f = self._new_tab('conformal')

        paned = tk.PanedWindow(f, orient=tk.HORIZONTAL, bg=self.theme['bg'],
                               sashwidth=4, sashrelief='flat')
        paned.pack(fill=tk.BOTH, expand=True)
        self._register_theme(paned, 'bg')

        left = tk.Frame(paned, bg=self.theme['bg_secondary'], width=380)
        left.pack_propagate(False)
        paned.add(left, width=600, minsize=600, stretch='never')
        self._register_theme(left, 'bg_secondary')

        self.conformal_container = tk.Frame(paned, bg=self.theme['bg'])
        paned.add(self.conformal_container, stretch='always')
        self._register_theme(self.conformal_container, 'bg')

        h = tk.Label(left, text="Конформные отображения",
                     font=self.fonts['label_bold'],
                     bg=self.theme['bg_secondary'],
                     fg=self.theme['accent_light'])
        h.pack(anchor='w', padx=12, pady=(10, 4))
        self._register_theme(h, 'bg_secondary', 'accent_light')

        func_frame = tk.LabelFrame(left, text="w = f(z)  (из → в)",
                                   bg=self.theme['bg_secondary'],
                                   fg=self.theme['fg_secondary'],
                                   font=self.fonts['small'])
        func_frame.pack(fill=tk.X, padx=12, pady=4)
        self._register_theme(func_frame, 'bg_secondary', 'fg_secondary')

        row_from = tk.Frame(func_frame, bg=self.theme['bg_secondary'])
        row_from.pack(fill=tk.X, padx=6, pady=(6, 2))
        self._register_theme(row_from, 'bg_secondary')
        tk.Label(row_from, bg=self.theme['bg_secondary'],
                 fg=self.theme['fg_secondary'],
                 font=self.fonts['small']).pack(side=tk.LEFT)
        self.conf_from_var = tk.StringVar(value="z")
        self.conf_from = ttk.Combobox(row_from, textvariable=self.conf_from_var,
                                      font=self.fonts['entry'],
                                      values=(
                                          "z", "z^2", "z^3",
                                          "1/z", "1/z^2",
                                          "(z-I)/(z+I)",
                                          "(z-1)/(z+1)",
                                          "(z+1)/(z-1)",
                                          "(z^2-1)/(z^2+1)",
                                          "z + 1/z",
                                          "exp(z)", "log(z)",
                                          "sin(z)", "cos(z)",
                                          "sqrt(z)",
                                          "I*z", "-z", "z + I", "z - 1",
                                      ))
        self.conf_from.pack(fill=tk.X, padx=6, pady=2)
        self._register_clipboard(self.conf_from)

        row_to = tk.Frame(func_frame, bg=self.theme['bg_secondary'])
        row_to.pack(fill=tk.X, padx=6, pady=(2, 6))
        self._register_theme(row_to, 'bg_secondary')
        tk.Label(row_to, bg=self.theme['bg_secondary'],
                 fg=self.theme['fg_secondary'],
                 font=self.fonts['small']).pack(side=tk.LEFT)
        self.conf_to_var = tk.StringVar(value="z^2")
        self.conf_to = ttk.Combobox(row_to, textvariable=self.conf_to_var,
                                    font=self.fonts['entry'],
                                    values=(
                                        "z", "z^2", "z^3",
                                        "1/z", "1/z^2",
                                        "(z-I)/(z+I)",
                                        "(z-1)/(z+1)",
                                        "(z+1)/(z-1)",
                                        "(z^2-1)/(z^2+1)",
                                        "z + 1/z",
                                        "exp(z)", "log(z)",
                                        "sin(z)", "cos(z)",
                                        "sqrt(z)",
                                        "I*z", "-z", "z + I", "z - 1",
                                    ))
        self.conf_to.pack(fill=tk.X, padx=6, pady=2)
        self._register_clipboard(self.conf_to)

        grid_frame = tk.LabelFrame(left, text="Тип сетки",
                                   bg=self.theme['bg_secondary'],
                                   fg=self.theme['fg_secondary'],
                                   font=self.fonts['small'])
        grid_frame.pack(fill=tk.X, padx=12, pady=4)
        self._register_theme(grid_frame, 'bg_secondary', 'fg_secondary')

        self.conf_grid_type = tk.StringVar(value='rect')
        for txt, val in [
            ("Прямоугольная сетка", 'rect'),
            ("Полярная сетка", 'polar'),
            ("Окружность", 'circle'),
            ("Прямоугольник (контур)", 'rect_outline'),
        ]:
            rb = tk.Radiobutton(grid_frame, text=txt,
                                variable=self.conf_grid_type, value=val,
                                bg=self.theme['bg_secondary'],
                                fg=self.theme['fg_secondary'],
                                selectcolor=self.theme['bg_tertiary'],
                                activebackground=self.theme['bg_secondary'],
                                font=self.fonts['small'])
            rb.pack(anchor='w', padx=4, pady=1)
            self._register_theme(rb, 'bg_secondary', 'fg_secondary')

        range_frame = tk.LabelFrame(left, text="Диапазон z-плоскости",
                                    bg=self.theme['bg_secondary'],
                                    fg=self.theme['fg_secondary'],
                                    font=self.fonts['small'])
        range_frame.pack(fill=tk.X, padx=12, pady=4)
        self._register_theme(range_frame, 'bg_secondary', 'fg_secondary')

        row_r = tk.Frame(range_frame, bg=self.theme['bg_secondary'])
        row_r.pack(fill=tk.X, padx=4, pady=3)
        self._register_theme(row_r, 'bg_secondary')

        self.conf_range_entries = {}
        for i, (lbl_text, default) in enumerate([
            ("Re от:", "-5"), ("до:", "5"),
            ("Im от:", "-5"), ("до:", "5"),
        ]):
            lbl = tk.Label(row_r, text=lbl_text,
                           bg=self.theme['bg_secondary'],
                           fg=self.theme['fg_secondary'],
                           font=self.fonts['small'])
            lbl.pack(side=tk.LEFT, padx=(2, 1))
            self._register_theme(lbl, 'bg_secondary', 'fg_secondary')

            e = tk.Entry(row_r, width=4,
                         bg=self.theme['input_bg'],
                         fg=self.theme['fg'],
                         font=('Consolas', 9),
                         insertbackground=self.theme['accent'],
                         relief=tk.FLAT)
            e.insert(0, default)
            e.pack(side=tk.LEFT, padx=(0, 3))
            key = {0: 're_min', 1: 're_max', 2: 'im_min', 3: 'im_max'}[i]
            self.conf_range_entries[key] = e
            self._register_theme(e, 'input_bg', 'fg')
            self._register_clipboard(e)

        speed_frame = tk.LabelFrame(left, text="Анимация",
                                    bg=self.theme['bg_secondary'],
                                    fg=self.theme['fg_secondary'],
                                    font=self.fonts['small'])
        speed_frame.pack(fill=tk.X, padx=12, pady=4)
        self._register_theme(speed_frame, 'bg_secondary', 'fg_secondary')

        row_s = tk.Frame(speed_frame, bg=self.theme['bg_secondary'])
        row_s.pack(fill=tk.X, padx=4, pady=3)
        self._register_theme(row_s, 'bg_secondary')

        self.conf_anim_entries = {}
        for lbl_text, key, default, w in [
            ("кадров", 'кадров', "120", 5),
            ("мс/кадр", 'мс/кадр', "40", 5),
        ]:
            lbl = tk.Label(row_s, text=lbl_text,
                           bg=self.theme['bg_secondary'],
                           fg=self.theme['fg_secondary'],
                           font=self.fonts['small'])
            lbl.pack(side=tk.LEFT, padx=(4, 1))
            self._register_theme(lbl, 'bg_secondary', 'fg_secondary')
            e = tk.Entry(row_s, width=w,
                         bg=self.theme['input_bg'],
                         fg=self.theme['fg'],
                         font=('Consolas', 10),
                         insertbackground=self.theme['accent'],
                         relief=tk.FLAT)
            e.insert(0, default)
            e.pack(side=tk.LEFT, padx=(0, 3))
            self.conf_anim_entries[key] = e
            self._register_theme(e, 'input_bg', 'fg')
            self._register_clipboard(e)

        act = tk.Frame(left, bg=self.theme['bg_secondary'])
        act.pack(fill=tk.X, padx=12, pady=8)
        self._register_theme(act, 'bg_secondary')

        self._make_primary_button(act, "Анимировать",
                                  self._draw_conformal).pack(fill=tk.X, pady=3)
        self._make_button(act, "PNG",
                          self._export_conformal).pack(fill=tk.X, pady=3)
        self._make_button(act, "Очистить",
                          self._clear_conformal).pack(fill=tk.X, pady=3)

        hint = tk.Label(left,
                        text=(
                              "Зум: колесо\n"
                              "Панорама: ЛКМ\n" 
                              "Сброс: двойной клик\n"
                              ),
                        bg=self.theme['bg_secondary'],
                        fg=self.theme['text_secondary'],
                        font=self.fonts['small'],
                        justify=tk.LEFT)
        hint.pack(anchor='w', padx=12, pady=(4, 8))
        self._register_theme(hint, 'bg_secondary', 'text_secondary')

        self.conf_figure = None
        self.conf_canvas = None
        self._conf_resize_job = None
        self._conf_initial_limits = None
        self._conf_pan_start = None
        self._conf_mouse_cids: List[int] = []

        self.conf_label = tk.Label(self.conformal_container,
                                   text="Введите f(z) и нажмите 'Анимировать'",
                                   font=('Segoe UI', 13),
                                   bg=self.theme['bg'],
                                   fg=self.theme['fg_secondary'])
        self.conf_label.pack(expand=True)
        self._register_theme(self.conf_label, 'bg', 'fg_secondary')

    def _tab_history(self):
        f = self._new_tab('history')

        top = tk.Frame(f, bg=self.theme['bg_secondary'])
        top.pack(fill=tk.X, padx=12, pady=8)
        self._register_theme(top, 'bg_secondary')

        h = tk.Label(top, text="История решений",
                     font=self.fonts['label_bold'],
                     bg=self.theme['bg_secondary'],
                     fg=self.theme['accent_light'])
        h.pack(side=tk.LEFT)
        self._register_theme(h, 'bg_secondary', 'accent_light')

        self._make_button(top, "Очистить всю", self._clear_history).pack(side=tk.RIGHT)

        self.history_text = scrolledtext.ScrolledText(f,
                                                      bg=self.theme['output_bg'],
                                                      fg=self.theme['fg'],
                                                      font=self.fonts['output'],
                                                      insertbackground=self.theme['accent'],
                                                      relief=tk.FLAT,
                                                      padx=12, pady=8,
                                                      wrap=tk.WORD,
                                                      highlightthickness=0)
        self.history_text.pack(fill=tk.BOTH, expand=True, padx=12, pady=8)
        self.history_text.config(state=tk.DISABLED)
        self._register_theme(self.history_text, 'output_bg', 'fg')

    def _tab_help(self):
        f = self._new_tab('help')

        top = tk.Frame(f, bg=self.theme['bg_secondary'])
        top.pack(fill=tk.X, padx=12, pady=8)
        self._register_theme(top, 'bg_secondary')

        h = tk.Label(top, text="Справка",
                     font=self.fonts['label_bold'],
                     bg=self.theme['bg_secondary'],
                     fg=self.theme['accent_light'])
        h.pack(side=tk.LEFT)
        self._register_theme(h, 'bg_secondary', 'accent_light')

        self.theme_btn = self._make_button(top, "Сменить тему", self._toggle_theme)
        self.theme_btn.pack(side=tk.RIGHT)

        self.help_text = scrolledtext.ScrolledText(f,
                                                   bg=self.theme['output_bg'],
                                                   fg=self.theme['fg_secondary'],
                                                   font=self.fonts['label'],
                                                   relief=tk.FLAT,
                                                   padx=14, pady=12,
                                                   wrap=tk.WORD,
                                                   highlightthickness=0)
        self.help_text.pack(fill=tk.BOTH, expand=True, padx=12, pady=8)
        self.help_text.insert('1.0', self._help_content())
        self.help_text.config(state=tk.DISABLED)
        self._register_theme(self.help_text, 'output_bg', 'fg_secondary')

    @staticmethod
    def _help_content() -> str:
        return """======================================================
              VLADIK MATEMATIK v7.2
======================================================

АВТОНОМНЫЙ МАТЕМАТИЧЕСКИЙ ДВИЖОК

──────────────────────────────────────────────────────
УРАВНЕНИЯ / ОДУ
──────────────────────────────────────────────────────
  Алгебраические:  x^2 - 5x + 6 = 0
  Системы:         x + y = 3; x - y = 1
  Неравенства:     x^2 - 4 < 0

  ОДУ (штрихи):
     y' - y = e^x
     y'' + y = 0
     y''' - y = 0

  ОДУ (дифференциалы):
     dy/dx - y = 0
     d^2y/dx^2 + y = 0
     d^3y/dx^3 - y = 0

  Мнимая единица задается как заглавная I
──────────────────────────────────────────────────────
АЛГЕБРА
──────────────────────────────────────────────────────
  • d/dx, ∫ dx, ∫ₐᵇ dx, lim
  • Ряд Тейлора
  • Ряд Фурье — f(x), период T, N членов
  • min / max на отрезке

  Мнимая единица задается как заглавная I
──────────────────────────────────────────────────────
ГРАФИКИ
──────────────────────────────────────────────────────
  2D: y = f(x)
  3D: z = f(x, y)
  Функции с параметром t анимируются.
  Примеры: sin(x), x^2, sin(x - t), sin(x)*cos(y)

  Управление после построения:
    колесо мыши — зум
    ЛКМ + движение — панорамирование
    двойной клик — сброс

──────────────────────────────────────────────────────
КОНФОРМНЫЕ ОТОБРАЖЕНИЯ
──────────────────────────────────────────────────────
  w = f(z) — функция комплексного переменного.
  Плавный переход z → f(z) с настраиваемой
  скоростью (кадров / мс на кадр).

  Примеры:
    z, z^2, 1/z, (z-1)/(z+1), exp(z), sin(z)

  Управление после построения:
    колесо мыши — зум
    ЛКМ + движение — панорамирование
    двойной клик — сброс

  Мнимая единица задается как заглавная I
──────────────────────────────────────────────────────
ГОРЯЧИЕ КЛАВИШИ
──────────────────────────────────────────────────────
  Ctrl+Enter      Решить
  Ctrl+L          Очистить ввод
  Ctrl+S          Сохранить график
  Ctrl+H          История
  Ctrl+T          Сменить тему
  Ctrl+O          Открыть задачу
  Ctrl+Shift+S    Сохранить задачу
  F5              Построить график
  Escape          Очистить вывод

======================================================
  Дубна, 2026
"""

    def _make_button(self, parent, text, cmd, padx=12, pady=6,
                     fg_color=None, **kw) -> tk.Button:
        fg = fg_color if fg_color else self.theme['fg_secondary']
        kw.setdefault('padx', padx)
        kw.setdefault('pady', pady)

        btn = tk.Button(parent, text=text,
                        bg=self.theme['bg_tertiary'],
                        fg=fg,
                        font=self.fonts['button'],
                        relief=tk.FLAT, borderwidth=0,
                        activebackground=self.theme['accent'],
                        activeforeground='white',
                        command=cmd, **kw)

        def on_enter(_):
            if btn['state'] != tk.DISABLED:
                btn.config(bg=self.theme['border'], fg=self.theme['fg'])

        def on_leave(_):
            if btn['state'] != tk.DISABLED:
                btn.config(bg=self.theme['bg_tertiary'], fg=fg)

        btn.bind('<Enter>', on_enter)
        btn.bind('<Leave>', on_leave)
        self._theme_buttons.append((btn, 'secondary'))
        return btn

    def _make_primary_button(self, parent, text, cmd, **kw) -> tk.Button:
        kw.setdefault('padx', 18)
        kw.setdefault('pady', 8)

        btn = tk.Button(parent, text=text,
                        bg=self.theme['accent'],
                        fg='white',
                        font=self.fonts['button_bold'],
                        relief=tk.FLAT, borderwidth=0,
                        activebackground=self.theme['accent_hover'],
                        activeforeground='white',
                        command=cmd, **kw)
        self._theme_buttons.append((btn, 'primary'))
        return btn

    def _bind_hotkeys(self):
        self.root.bind('<Control-Return>', lambda e: self._solve_equation())
        self.root.bind('<Control-l>', lambda e: self._clear_eq_output())
        self.root.bind('<Control-s>', lambda e: self._export_plot())
        self.root.bind('<Control-S>', lambda e: self._save_task())
        self.root.bind('<Control-o>', lambda e: self._open_task())
        self.root.bind('<Control-h>', lambda e: self._switch_tab('history'))
        self.root.bind('<Control-t>', lambda e: self._toggle_theme())
        self.root.bind('<F5>', lambda e: self._plot())
        self.root.bind('<Escape>', lambda e: self._clear_all_outputs())

    def _update_var_list(self):
        text = self.eq_input.get('1.0', tk.END).strip()
        if not text:
            return
        try:
            syms = self.core.get_all_symbols(text)
            values = ("auto",) + tuple(str(s) for s in syms)
            self.var_combo['values'] = values
            if self.target_var.get() not in values:
                self.target_var.set("auto")
            self.status_var.set(f"Найдено переменных: {len(syms)}")
        except Exception as e:
            self.status_var.set(f"Внимание: {e}")

    def _solve_equation(self):
        problem = self.eq_input.get('1.0', tk.END).strip()
        if not problem:
            messagebox.showwarning("Внимание", "Введите задачу")
            return
        if len(problem) > MAX_INPUT_LENGTH:
            messagebox.showerror("Ошибка",
                                 f"Слишком длинный ввод (> {MAX_INPUT_LENGTH})")
            return

        self._update_var_list()
        tv = self.target_var.get()
        target = None if tv == "auto" else tv

        self.status_var.set("Решение...")
        self.root.after(50, lambda: self._do_solve(problem, target))

    def _do_solve(self, problem: str, target_var: Optional[str]):
        try:
            result = self.solver.solve(
                problem,
                problem_type='auto',
                complex_mode=self.complex_var.get(),
                target_var=target_var,
                show_steps=self.show_steps_var.get(),
            )
        except Exception as e:
            log.exception("solve")
            self.status_var.set("Ошибка")
            messagebox.showerror("Ошибка", str(e))
            return

        self.eq_output.insert(tk.END, f"\n{'─' * 60}\n")
        self.eq_output.insert(tk.END, f"Задача: {problem}\n")
        self.eq_output.insert(tk.END,
                              f"Время: {humanize_time(result.get('elapsed', 0))}  "
                              f"[{result.get('engine', 'SymPy')}]\n")

        if result.get('success'):
            verified = result.get('verified')
            if verified is True:
                mark = " (проверено)"
            elif verified is False:
                mark = " (проверка не пройдена)"
            else:
                mark = ""
            self.eq_output.insert(tk.END, f"Решение{mark}:\n")
            for line in str(result.get('formatted', '')).split('\n'):
                if line.strip():
                    self.eq_output.insert(tk.END, f"  {line}\n")

            if self.show_steps_var.get() and result.get('steps'):
                self.eq_output.insert(tk.END, "\nШаги:\n")
                for line in result['steps'].split('\n'):
                    self.eq_output.insert(tk.END, f"  {line}\n")

            self.status_var.set(
                f"Готово ({humanize_time(result.get('elapsed', 0))})")
        else:
            self.eq_output.insert(tk.END, f"Ошибка: {result.get('error')}\n")
            self.status_var.set("Ошибка")

        self.eq_output.see(tk.END)

        self.history.add(HistoryEntry(
            timestamp=datetime.now().isoformat(timespec='seconds'),
            problem=problem,
            problem_type=result.get('type', 'equation'),
            result=result.get('formatted', ''),
            success=bool(result.get('success')),
            elapsed=result.get('elapsed', 0.0),
            engine=result.get('engine', 'SymPy'),
        ))
        self._refresh_history()

    def _clear_eq_output(self):
        self.eq_output.delete('1.0', tk.END)

    def _insert_example(self):
        examples = [
            "x^2 - 5x + 6 = 0",
            "x^2 + 1 = 0",
            "x + y = 3; x - y = 1",
            "x^2 - 4 < 0",
            "y'' + y = 0",
            "y' - y = e^x",
            "y''' - 6y'' + 11y' - 6y = 0",
            "d^4y/dx^4 + y = 0",
        ]
        idx = simpledialog.askinteger("Пример", f"Номер (1-{len(examples)}):",
                                      minvalue=1, maxvalue=len(examples)) or 0
        if 1 <= idx <= len(examples):
            self.eq_input.delete('1.0', tk.END)
            self.eq_input.insert('1.0', examples[idx - 1])

    def _copy_result(self):
        try:
            focused = self.root.focus_get()
        except Exception:
            focused = None
        text = ""
        if focused is self.eq_output:
            try:
                text = self.eq_output.get(tk.SEL_FIRST, tk.SEL_LAST)
            except tk.TclError:
                text = self.eq_output.get('1.0', tk.END)
        else:
            text = self.eq_output.get('1.0', tk.END)
        if text.strip():
            self.root.clipboard_clear()
            self.root.clipboard_append(text)
            self.status_var.set("Скопировано в буфер")
        else:
            self.status_var.set("Нечего копировать")

    def _calc_args(self):
        expr = self.calc_input.get().strip()
        var = self.calc_var.get().strip() or 'x'
        return expr, var

    def _calc_order(self) -> int:
        try:
            return int(self.calc_order.get().strip() or 1)
        except Exception:
            return 1

    def _calc_point(self) -> str:
        return self.calc_point.get().strip() or '0'

    def _write_calc(self, text: str, title: str = ""):
        self.calc_output.insert(tk.END, f"\n{'─' * 60}\n")
        if title:
            self.calc_output.insert(tk.END, f"{title}\n")
        self.calc_output.insert(tk.END, f"  {text}\n")
        self.calc_output.see(tk.END)

    def _clear_calc_output(self):
        self.calc_output.delete('1.0', tk.END)
        self.status_var.set("Вывод очищен")

    def _copy_calc_output(self):
        try:
            focused = self.root.focus_get()
        except Exception:
            focused = None
        text = ""
        if focused is self.calc_output:
            try:
                text = self.calc_output.get(tk.SEL_FIRST, tk.SEL_LAST)
            except tk.TclError:
                text = self.calc_output.get('1.0', tk.END)
        else:
            text = self.calc_output.get('1.0', tk.END)
        if text.strip():
            self.root.clipboard_clear()
            self.root.clipboard_append(text)
            self.status_var.set("Скопировано в буфер")
        else:
            self.status_var.set("Нечего копировать")

    def _op_derivative(self):
        expr, var = self._calc_args()
        if not expr:
            self._write_calc("Пустой ввод", "Производная")
            return
        try:
            order = self._calc_order()
            res = self.advanced.derivative(expr, var, order)
            self._write_calc(f"d^{order}/d{var}^{order}({expr}) = {res}",
                             "Производная")
            self.status_var.set("Производная")
        except Exception as e:
            self._write_calc(f"Ошибка: {e}", "Производная")

    def _op_integral(self):
        expr, var = self._calc_args()
        if not expr:
            self._write_calc("Пустой ввод", "Интеграл")
            return
        try:
            res = self.advanced.integral(expr, var)
            self._write_calc(f"∫ {expr} d{var} = {res}", "Неопределённый интеграл")
            self.status_var.set("Интеграл")
        except Exception as e:
            self._write_calc(f"Ошибка: {e}", "Интеграл")

    def _op_definite_integral(self):
        expr, var = self._calc_args()
        if not expr:
            self._write_calc("Пустой ввод", "Интеграл")
            return
        try:
            a = float(self.calc_a.get() or 0)
            b = float(self.calc_b.get() or 1)
            res = self.advanced.integral(expr, var, a, b)
            self._write_calc(f"∫_{a}^{b} {expr} d{var} = {res}",
                             "Определённый интеграл")
            self.status_var.set("Интеграл")
        except Exception as e:
            self._write_calc(f"Ошибка: {e}", "Интеграл")

    def _op_limit(self):
        expr, var = self._calc_args()
        if not expr:
            self._write_calc("Пустой ввод", "Предел")
            return
        try:
            point = self._calc_point()
            res = self.advanced.limit(expr, var, point)
            self._write_calc(
                f"lim({expr}, {var} -> {point}) = {res}",
                "Предел")
            self.status_var.set("Предел")
        except Exception as e:
            self._write_calc(f"Ошибка: {e}", "Предел")

    def _op_series(self):
        expr, var = self._calc_args()
        if not expr:
            self._write_calc("Пустой ввод", "Ряд Тейлора")
            return
        try:
            order = self._calc_order()
            point = self._calc_point()
            res = self.advanced.series(expr, var, point, order)
            self._write_calc(
                f"Ряд Тейлора для {expr} в {var}={point}, порядок {order}:\n  {res}",
                "Ряд Тейлора")
            self.status_var.set("Ряд Тейлора")
        except Exception as e:
            self._write_calc(f"Ошибка: {e}", "Ряд Тейлора")

    def _op_fourier(self):
        expr, var = self._calc_args()
        if not expr:
            self._write_calc("Пустой ввод", "Ряд Фурье")
            return
        try:
            period_str = self.fourier_period.get().strip() or "2*pi"
            n_terms = int(self.fourier_n.get() or 5)
            n_terms = max(1, min(n_terms, 20))

            self.status_var.set("Ряд Фурье...")
            self.root.update_idletasks()

            res = self.advanced.fourier_series(expr, var, period_str, n_terms)
            self._write_calc(res, "Ряд Фурье")
            self.status_var.set("Ряд Фурье")
        except Exception as e:
            log.exception("fourier")
            self._write_calc(f"Ошибка: {e}", "Ряд Фурье")
            self.status_var.set("Ошибка")

    def _op_simplify(self):
        expr, _ = self._calc_args()
        if not expr:
            self._write_calc("Пустой ввод", "Упрощение")
            return
        try:
            res = self.advanced.simplify_expr(expr)
            self._write_calc(f"simplify({expr}) = {res}", "Упрощение")
        except Exception as e:
            self._write_calc(f"Ошибка: {e}", "Упрощение")

    def _op_expand(self):
        expr, _ = self._calc_args()
        if not expr:
            self._write_calc("Пустой ввод", "Раскрытие")
            return
        try:
            res = self.advanced.expand_expr(expr)
            self._write_calc(f"expand({expr}) = {res}", "Раскрытие")
        except Exception as e:
            self._write_calc(f"Ошибка: {e}", "Раскрытие")

    def _op_factor(self):
        expr, _ = self._calc_args()
        if not expr:
            self._write_calc("Пустой ввод", "Факторизация")
            return
        try:
            res = self.advanced.factor_expr(expr)
            self._write_calc(f"factor({expr}) = {res}", "Факторизация")
        except Exception as e:
            self._write_calc(f"Ошибка: {e}", "Факторизация")

    def _op_min(self):
        expr, var = self._calc_args()
        if not expr:
            self._write_calc("Пустой ввод", "Минимум")
            return
        try:
            a = float(self.calc_a.get() or -10)
            b = float(self.calc_b.get() or 10)
            res = self.advanced.solve_minimize(expr, var, a, b)
            self._write_calc(res, "Минимум")
        except Exception as e:
            self._write_calc(f"Ошибка: {e}", "Минимум")

    def _op_max(self):
        expr, var = self._calc_args()
        if not expr:
            self._write_calc("Пустой ввод", "Максимум")
            return
        try:
            a = float(self.calc_a.get() or -10)
            b = float(self.calc_b.get() or 10)
            res = self.advanced.solve_maximize(expr, var, a, b)
            self._write_calc(res, "Максимум")
        except Exception as e:
            self._write_calc(f"Ошибка: {e}", "Максимум")

    def _op_matrix(self):
        a_str = self.mat_a.get().strip()
        b_str = self.mat_b.get().strip() or None
        if not a_str:
            messagebox.showwarning("Внимание", "Введите матрицу A")
            return
        try:
            res = self.advanced.matrix_ops(a_str, b_str)
            self.mat_output.insert(tk.END, f"\n{'─' * 60}\n")
            for k, v in res.items():
                self.mat_output.insert(tk.END, f"{k}:\n  {v}\n")
            self.mat_output.see(tk.END)
            self.status_var.set("Матрицы")
        except Exception as e:
            self.mat_output.insert(tk.END, f"\nОшибка: {e}\n")
            self.mat_output.see(tk.END)
            self.status_var.set("Ошибка")

    def _refresh_func_list(self):
        self.func_list.delete(0, tk.END)
        for i, fn in enumerate(self.functions):
            display = f"{i+1}. {fn}"
            self.func_list.insert(tk.END, display)

    def _add_function(self):
        fn = self.new_func.get().strip()
        if fn:
            self.functions.append(fn)
            self._refresh_func_list()
            self.new_func.set('')
            try:
                self.func_list.selection_clear(0, tk.END)
                self.func_list.selection_set(tk.END)
                self.func_list.see(tk.END)
            except Exception:
                pass
            self.status_var.set(f"Добавлено: {fn}")

    def _edit_function(self):
        sel = self.func_list.curselection()
        if not sel:
            messagebox.showinfo("Информация", "Выберите функцию в списке")
            return
        idx = sel[0]
        if idx >= len(self.functions):
            return
        current = self.functions[idx]

        new_val = simpledialog.askstring(
            "Редактировать функцию",
            f"Функция #{idx + 1}:",
            initialvalue=current,
            parent=self.root,
        )
        if new_val is None:
            return

        new_val = new_val.strip()
        if not new_val:
            messagebox.showwarning("Внимание", "Пустая функция")
            return

        self.functions[idx] = new_val
        self._refresh_func_list()

        try:
            self.func_list.selection_clear(0, tk.END)
            self.func_list.selection_set(idx)
            self.func_list.see(idx)
        except Exception:
            pass

        self.status_var.set(f"Изменено: {new_val}")

    def _remove_function(self):
        sel = self.func_list.curselection()
        if not sel:
            messagebox.showinfo("Информация", "Выберите функцию в списке")
            return
        idx = sel[0]
        if idx >= len(self.functions):
            return
        removed = self.functions.pop(idx)
        self._refresh_func_list()
        self.status_var.set(f"Удалено: {removed}")

    def _clear_functions(self):
        if not self.functions:
            return
        if messagebox.askyesno("Подтверждение", "Удалить все функции?"):
            self.functions = []
            self._refresh_func_list()
            self.status_var.set("Все функции очищены")

    def _plot_cfg(self) -> Optional[PlotConfig]:
        def get(k):
            try:
                return float(self.range_entries[k].get())
            except Exception:
                raise ValueError(f"Неверное значение для {k}")
        try:
            cfg = PlotConfig(x_min=get('x_min'), x_max=get('x_max'),
                             y_min=get('y_min'), y_max=get('y_max'))
        except ValueError as e:
            messagebox.showerror("Ошибка диапазона", str(e))
            return None

        if cfg.x_min >= cfg.x_max:
            messagebox.showerror("Ошибка", "x_min должен быть меньше x_max")
            return None
        if cfg.y_min >= cfg.y_max:
            messagebox.showerror("Ошибка", "y_min должен быть меньше y_max")
            return None

        self.config.x_min, self.config.x_max = cfg.x_min, cfg.x_max
        self.config.y_min, self.config.y_max = cfg.y_min, cfg.y_max
        return cfg

    def _anim_params(self) -> Optional[Tuple[float, float, int, int]]:
        try:
            t_min = float(self.anim_entries['t_min'].get())
            t_max = float(self.anim_entries['t_max'].get())
            frames = int(self.anim_entries['кадров'].get())
            interval = int(self.anim_entries['мс/кадр'].get())
        except Exception as e:
            messagebox.showerror("Ошибка параметров анимации", str(e))
            return None
        if t_min >= t_max:
            messagebox.showerror("Ошибка", "t_min должен быть меньше t_max")
            return None
        frames = max(2, min(frames, 600))
        interval = max(10, interval)
        return t_min, t_max, frames, interval

    def _plot(self):
        functions = list(self.functions)
        if not functions:
            messagebox.showwarning("Внимание", "Добавьте хотя бы одну функцию")
            return

        cfg = self._plot_cfg()
        if cfg is None:
            return

        ptype = self.plot_type.get()

        if self.plot_label is not None:
            try:
                self.plot_label.destroy()
            except Exception:
                pass
            self.plot_label = None

        try:
            t_min, t_max, frames, interval = self._anim_params() or (0.0, 10.0, 120, 40)

            if ptype == '2d':
                self.plot_manager.plot_2d(
                    functions, cfg, self.core,
                    t_start=t_min, t_end=t_max,
                    n_frames=frames, interval_ms=interval
                )
            else:
                if len(functions) > 1:
                    messagebox.showinfo("Информация",
                                        "В 3D строится только первая функция")
                self.plot_manager.plot_3d(
                    functions, cfg, self.core,
                    t_start=t_min, t_end=t_max,
                    n_frames=frames, interval_ms=interval
                )

            self.anim_btn.config(text="Анимация")
            self.status_var.set("Построено")
        except Exception as e:
            log.exception("plot")
            self.status_var.set(f"Ошибка: {e}")
            messagebox.showerror("Ошибка графика", str(e))

    def _toggle_animation(self):
        pm = self.plot_manager

        if pm._anim_data is None or not pm._anim_data.get('has_anim'):
            messagebox.showinfo(
                "Информация",
                "Нет функций с параметром t.\n\n"
                "Добавьте функцию, содержащую t, например:\n"
                "  sin(x - t)\n"
                "  exp(-(x-t)^2)\n"
                "  sin(sqrt(x^2+y^2) - t)\n"
                "и постройте график снова."
            )
            return

        if pm.is_animating:
            pm.stop_animation()
            self.anim_btn.config(text="Анимация")
            self.status_var.set("Анимация остановлена")
        else:
            if pm.start_animation():
                self.anim_btn.config(text="Стоп")
                self.status_var.set("Анимация запущена")

    def _toggle_rotation(self):
        if not self.plot_manager.toggle_rotation():
            messagebox.showinfo("Информация", "Сначала постройте 3D график")
            return
        if self.plot_manager.is_rotating:
            self.rotate_btn.config(text="Стоп")
        else:
            self.rotate_btn.config(text="3D")

    def _export_plot(self):
        if self.plot_manager.figure is None:
            messagebox.showinfo("Информация", "Сначала постройте график")
            return
        path = filedialog.asksaveasfilename(
            defaultextension=".png",
            filetypes=[("PNG", "*.png"), ("PDF", "*.pdf"), ("SVG", "*.svg")],
            initialfile="vladik_plot.png",
        )
        if path:
            try:
                self.plot_manager.export(path)
                self.status_var.set(f"Сохранено: {os.path.basename(path)}")
            except Exception as e:
                messagebox.showerror("Ошибка", str(e))

    def _clear_plot(self):
        self.plot_manager.stop_animation()
        self.plot_manager.clear()
        self.plot_label = tk.Label(self.plot_container,
                                   text="Введите функции и нажмите 'Построить'\n"
                                        "Зум: колесо · Панорама: ЛКМ · Сброс: двойной клик",
                                   font=('Segoe UI', 12),
                                   bg=self.theme['bg'],
                                   fg=self.theme['fg_secondary'],
                                   justify=tk.CENTER)
        self.plot_label.pack(expand=True)
        self._register_theme(self.plot_label, 'bg', 'fg_secondary')
        self.rotate_btn.config(text="3D")
        self.anim_btn.config(text="Анимация")
        self.status_var.set("График очищен")

    def _draw_conformal(self):
        fz_from = self.conf_from_var.get().strip() or 'z'
        fz_to = self.conf_to_var.get().strip() or 'z^2'

        def get_float(key, default):
            try:
                return float(self.conf_range_entries[key].get())
            except Exception:
                return default

        re_min = get_float('re_min', -3)
        re_max = get_float('re_max', 3)
        im_min = get_float('im_min', -3)
        im_max = get_float('im_max', 3)

        if re_min >= re_max or im_min >= im_max:
            messagebox.showerror("Ошибка", "Неверный диапазон")
            return

        try:
            f_from, _ = self.conformal.compile_fz(fz_from)
            f_to, _ = self.conformal.compile_fz(fz_to)
        except Exception as e:
            messagebox.showerror("Ошибка", f"Не могу разобрать f(z): {e}")
            return

        try:
            n_frames = int(self.conf_anim_entries['кадров'].get() or 30)
        except Exception:
            n_frames = 30
        try:
            interval = int(self.conf_anim_entries['мс/кадр'].get() or 40)
        except Exception:
            interval = 40
        n_frames = max(2, min(n_frames, 300))
        interval = max(10, interval)

        grid_type = self.conf_grid_type.get()

        if grid_type == 'rect':
            lines = self.conformal.rectangular_grid(re_min, re_max, im_min, im_max,
                                                    n_lines=11, n_points=200)
        elif grid_type == 'polar':
            r_max = max(abs(re_min), abs(re_max), abs(im_min), abs(im_max))
            lines = self.conformal.polar_grid(r_max, n_radii=6, n_angles=12,
                                              n_points=200)
        elif grid_type == 'circle':
            lines = self.conformal.circle_grid(center=0, radius=1.0, n_points=400)
        elif grid_type == 'rect_outline':
            lines = self.conformal.rect_outline_grid(re_min, re_max, im_min, im_max)
        else:
            lines = self.conformal.rectangular_grid(re_min, re_max, im_min, im_max)

        for w in self.conformal_container.winfo_children():
            w.destroy()
        if self.conf_label is not None:
            try:
                self.conf_label.destroy()
            except Exception:
                pass
            self.conf_label = None

        fig = Figure(dpi=100, constrained_layout=False)
        fig.patch.set_facecolor(self.theme['bg'])

        ax = fig.add_subplot(111)
        ax.set_facecolor(self.theme['bg'])
        ax.grid(True, alpha=0.15, color=self.theme['grid'], linestyle='--')
        ax.tick_params(colors=self.theme['fg_secondary'], labelsize=7)
        ax.spines['left'].set_color(self.theme['fg_secondary'])
        ax.spines['bottom'].set_color(self.theme['fg_secondary'])
        ax.spines['top'].set_color('none')
        ax.spines['right'].set_color('none')
        # ВАЖНО: без adjustable='datalim' — иначе matplotlib ругается
        ax.set_aspect('equal', adjustable='box')

        frames = self.conformal.interpolate_mapping(
            f_from, f_to, lines, steps=n_frames)

        artists = []
        for w in frames[0]:
            if w.size == 0:
                artists.append(None)
                continue
            artists.append(ax.plot(w.real, w.imag,
                                   color=PLOT_COLORS[0],
                                   linewidth=0.8)[0])

        title = ax.set_title(f"{fz_from}  ->  {fz_to}",
                             color=self.theme['fg'], fontsize=10)

        canvas = FigureCanvasTkAgg(fig, self.conformal_container)
        canvas.draw()
        widget = canvas.get_tk_widget()
        widget.configure(highlightthickness=0, bd=0)
        widget.pack(fill=tk.BOTH, expand=True, padx=2, pady=2)

        self.conf_figure = fig
        self.conf_canvas = canvas
        self._conf_initial_limits = None

        self.conformal_container.update_idletasks()
        self._fit_conformal_figure()

        # Авто-границы по первому кадру
        def _set_limits_from_frame(frame):
            pts = [w for w in frame if w.size > 0]
            if not pts:
                return
            all_pts = np.concatenate(pts)
            re_, im_ = all_pts.real, all_pts.imag
            re_ = re_[np.isfinite(re_)]
            im_ = im_[np.isfinite(im_)]
            if len(re_) < 10 or len(im_) < 10:
                return
            rlo, rhi = np.percentile(re_, [1, 99])
            ilo, ihi = np.percentile(im_, [1, 99])
            rs = rhi - rlo
            is_ = ihi - ilo
            span = max(rs, is_, 1e-3)
            cx = (rlo + rhi) / 2
            cy = (ilo + ihi) / 2
            pad = 0.1 * span
            ax.set_xlim(cx - span / 2 - pad, cx + span / 2 + pad)
            ax.set_ylim(cy - span / 2 - pad, cy + span / 2 + pad)

        _set_limits_from_frame(frames[0])
        xl = ax.get_xlim()
        yl = ax.get_ylim()
        self._conf_initial_limits = (xl[0], xl[1], yl[0], yl[1])

        # Зум / панорамирование
        self._bind_conformal_interaction(canvas)

        state = {'k': 0, 'artists': artists, 'frames': frames, 'ax': ax,
                 'title': title}

        def _step():
            k = state['k']
            if k >= len(state['frames']):
                return
            frame = state['frames'][k]
            for art, w in zip(state['artists'], frame):
                if art is None or w.size == 0:
                    continue
                art.set_data(w.real, w.imag)
            if self.conf_canvas:
                self.conf_canvas.draw_idle()
            state['k'] += 1
            if state['k'] < len(state['frames']):
                self.conformal_container.after(interval, _step)

        _step()

        def _on_conf_resize(event=None):
            if self._conf_resize_job is not None:
                try:
                    self.conformal_container.after_cancel(self._conf_resize_job)
                except Exception:
                    pass
            self._conf_resize_job = self.conformal_container.after(
                80, self._fit_conformal_figure
            )
        self.conf_container_bind_id = self.conformal_container.bind(
            '<Configure>', _on_conf_resize, add='+'
        )

        self.status_var.set(f"Анимируется: {fz_from} -> {fz_to}")

    def _bind_conformal_interaction(self, canvas):
        ax = self.conf_figure.axes[0] if self.conf_figure else None
        if ax is None:
            return

        def on_scroll(event):
            if event.inaxes is None or event.inaxes is not ax:
                return
            xc, yc = event.xdata, event.ydata
            if xc is None or yc is None:
                return
            xl = ax.get_xlim()
            yl = ax.get_ylim()
            factor = 1.2 if event.button == 'up' else 1 / 1.2
            ax.set_xlim([xc - (xc - xl[0]) * factor, xc + (xl[1] - xc) * factor])
            ax.set_ylim([yc - (yc - yl[0]) * factor, yc + (yl[1] - yc) * factor])
            canvas.draw_idle()

        def on_press(event):
            if event.inaxes is None or event.inaxes is not ax:
                return
            if event.button == 1:
                try:
                    if event.dblclick:
                        if self._conf_initial_limits is not None:
                            x0, x1, y0, y1 = self._conf_initial_limits
                            ax.set_xlim(x0, x1)
                            ax.set_ylim(y0, y1)
                            canvas.draw_idle()
                        return
                except Exception:
                    pass
                self._conf_pan_start = (event.xdata, event.ydata)

        def on_motion(event):
            if self._conf_pan_start is None or event.inaxes is not ax:
                return
            x0, y0 = self._conf_pan_start
            if x0 is None or y0 is None:
                return
            x1, y1 = event.xdata, event.ydata
            if x1 is None or y1 is None:
                return
            dx = x0 - x1
            dy = y0 - y1
            xl = ax.get_xlim()
            yl = ax.get_ylim()
            ax.set_xlim(xl[0] + dx, xl[1] + dx)
            ax.set_ylim(yl[0] + dy, yl[1] + dy)
            canvas.draw_idle()

        def on_release(event):
            self._conf_pan_start = None

        def on_leave(event):
            self._conf_pan_start = None

        self._conf_mouse_cids = [
            canvas.mpl_connect('scroll_event', on_scroll),
            canvas.mpl_connect('button_press_event', on_press),
            canvas.mpl_connect('button_release_event', on_release),
            canvas.mpl_connect('motion_notify_event', on_motion),
            canvas.mpl_connect('axes_leave_event', on_leave),
        ]

    def _fit_conformal_figure(self):
        self._conf_resize_job = None
        if self.conf_figure is None or self.conf_canvas is None:
            return
        try:
            w = self.conformal_container.winfo_width()
            h = self.conformal_container.winfo_height()
            if w <= 1 or h <= 1:
                self._conf_resize_job = self.conformal_container.after(
                    80, self._fit_conformal_figure
                )
                return
            dpi = self.conf_figure.get_dpi() or 100
            new_w_in = max(2.0, w / dpi)
            new_h_in = max(2.0, h / dpi)
            cur_w, cur_h = self.conf_figure.get_size_inches()
            if abs(cur_w - new_w_in) > 0.1 or abs(cur_h - new_h_in) > 0.1:
                self.conf_figure.set_size_inches(new_w_in, new_h_in, forward=False)
                self.conf_canvas.draw_idle()
        except Exception as e:
            log.warning("_fit_conformal_figure: %s", e)

    def _export_conformal(self):
        if self.conf_figure is None:
            messagebox.showinfo("Информация", "Сначала постройте отображение")
            return
        path = filedialog.asksaveasfilename(
            defaultextension=".png",
            filetypes=[("PNG", "*.png"), ("PDF", "*.pdf"), ("SVG", "*.svg")],
            initialfile="conformal_map.png",
        )
        if path:
            try:
                self.conf_figure.savefig(path, dpi=200, bbox_inches='tight',
                                         facecolor=self.theme['bg'])
                self.status_var.set(f"Сохранено: {os.path.basename(path)}")
            except Exception as e:
                messagebox.showerror("Ошибка", str(e))

    def _clear_conformal(self):
        for w in self.conformal_container.winfo_children():
            w.destroy()
        self.conf_figure = None
        self.conf_canvas = None
        self._conf_initial_limits = None
        self._conf_pan_start = None
        self.conf_label = tk.Label(self.conformal_container,
                                   text="Введите f(z) и нажмите 'Анимировать'",
                                   font=('Segoe UI', 13),
                                   bg=self.theme['bg'],
                                   fg=self.theme['fg_secondary'])
        self.conf_label.pack(expand=True)
        self._register_theme(self.conf_label, 'bg', 'fg_secondary')
        self.status_var.set("Отображение очищено")

    def _refresh_history(self):
        self.history_text.config(state=tk.NORMAL)
        self.history_text.delete('1.0', tk.END)
        for e in self.history.entries:
            mark = "OK" if e.success else "FAIL"
            self.history_text.insert(
                tk.END,
                f"[{mark}] [{e.timestamp}] ({e.problem_type}, "
                f"{humanize_time(e.elapsed)})\n"
                f"   {truncate(e.problem, 120)}\n"
                f"   -> {truncate(e.result.replace(chr(10), ' | '), 200)}\n\n"
            )
        self.history_text.config(state=tk.DISABLED)

    def _clear_history(self):
        if messagebox.askyesno("Подтверждение", "Очистить всю историю?"):
            self.history.clear()
            self._refresh_history()

    def _toggle_theme(self):
        new_theme_name = 'light' if self.config.theme == 'dark' else 'dark'
        self.config.theme = new_theme_name
        self.theme = THEMES[new_theme_name]
        self._apply_theme()

    def _apply_theme(self):
        try:
            self.root.configure(bg=self.theme['bg'])
        except Exception:
            pass

        for widget, bg_key, fg_key in self._theme_widgets:
            try:
                cfg = {}
                if bg_key:
                    cfg['bg'] = self.theme[bg_key]
                    if isinstance(widget, tk.Button):
                        cfg['activebackground'] = self.theme['accent']
                if fg_key:
                    cfg['fg'] = self.theme[fg_key]
                    if isinstance(widget, tk.Text):
                        cfg['insertbackground'] = self.theme['accent']
                if isinstance(widget, tk.Checkbutton):
                    cfg['selectcolor'] = self.theme['bg_tertiary']
                if isinstance(widget, tk.Radiobutton):
                    cfg['selectcolor'] = self.theme['bg_tertiary']
                if cfg:
                    widget.configure(**cfg)
            except Exception:
                pass

        for btn, kind in self._theme_buttons:
            try:
                if kind == 'primary':
                    btn.config(bg=self.theme['accent'],
                               activebackground=self.theme['accent_hover'])
                else:
                    if btn['state'] != tk.DISABLED:
                        btn.config(bg=self.theme['bg_tertiary'],
                                   fg=self.theme['fg_secondary'],
                                   activebackground=self.theme['accent'])
            except Exception:
                pass

        for n, btn in self.tab_buttons.items():
            if n == self.config.last_tab:
                btn.config(bg=self.theme['accent'], fg='white')
            else:
                btn.config(bg=self.theme['bg_tertiary'],
                           fg=self.theme['fg_secondary'])

        try:
            self.plot_manager.set_theme(self.theme)
        except Exception:
            pass

        try:
            self.status_bar.config(bg=self.theme['bg'],
                                   fg=self.theme['text_secondary'])
        except Exception:
            pass

        self.status_var.set("Тема изменена")

    def _save_task(self):
        data = {
            'equation': self.eq_input.get('1.0', tk.END).strip(),
            'complex_mode': bool(self.complex_var.get()),
            'calc_input': self.calc_input.get(),
            'calc_var': self.calc_var.get(),
            'calc_order': self.calc_order.get(),
            'calc_point': self.calc_point.get(),
            'fourier_period': self.fourier_period.get(),
            'fourier_n': self.fourier_n.get(),
            'mat_a': self.mat_a.get(),
            'mat_b': self.mat_b.get(),
            'functions': list(self.functions),
            'plot_type': self.plot_type.get(),
            'conf_from': self.conf_from_var.get(),
            'conf_to': self.conf_to_var.get(),
            'conf_grid_type': self.conf_grid_type.get(),
            'conf_anim': {k: v.get() for k, v in self.conf_anim_entries.items()},
            'conf_ranges': {k: v.get() for k, v in self.conf_range_entries.items()},
            'ranges': {k: v.get() for k, v in self.range_entries.items()},
            'anim': {k: v.get() for k, v in self.anim_entries.items()},
        }
        path = filedialog.asksaveasfilename(
            defaultextension=".json",
            filetypes=[("JSON", "*.json")],
            initialfile="vladik_task.json",
        )
        if not path:
            return
        try:
            with open(path, 'w', encoding='utf-8') as f:
                json.dump(data, f, indent=2, ensure_ascii=False)
            self.status_var.set(f"Задача сохранена: {os.path.basename(path)}")
        except Exception as e:
            messagebox.showerror("Ошибка", str(e))

    def _open_task(self):
        path = filedialog.askopenfilename(filetypes=[("JSON", "*.json")])
        if not path:
            return
        try:
            with open(path, 'r', encoding='utf-8') as f:
                data = json.load(f)
        except Exception as e:
            messagebox.showerror("Ошибка", str(e))
            return

        try:
            if 'equation' in data:
                self.eq_input.delete('1.0', tk.END)
                self.eq_input.insert('1.0', data['equation'])
            if 'complex_mode' in data:
                self.complex_var.set(bool(data['complex_mode']))
            if 'calc_input' in data:
                self.calc_input.delete(0, tk.END)
                self.calc_input.insert(0, data['calc_input'])
            if 'calc_var' in data:
                self.calc_var.delete(0, tk.END)
                self.calc_var.insert(0, data['calc_var'])
            if 'calc_order' in data:
                self.calc_order.delete(0, tk.END)
                self.calc_order.insert(0, data['calc_order'])
            if 'calc_point' in data:
                self.calc_point.delete(0, tk.END)
                self.calc_point.insert(0, data['calc_point'])
            if 'fourier_period' in data:
                self.fourier_period.delete(0, tk.END)
                self.fourier_period.insert(0, data['fourier_period'])
            if 'fourier_n' in data:
                self.fourier_n.delete(0, tk.END)
                self.fourier_n.insert(0, data['fourier_n'])
            if 'mat_a' in data:
                self.mat_a.delete(0, tk.END)
                self.mat_a.insert(0, data['mat_a'])
            if 'mat_b' in data:
                self.mat_b.delete(0, tk.END)
                self.mat_b.insert(0, data['mat_b'])
            if 'functions' in data:
                self.functions = list(data['functions'])
                self._refresh_func_list()
            if 'plot_type' in data:
                pt = data['plot_type']
                if pt not in ('2d', '3d'):
                    pt = '2d'
                self.plot_type.set(pt)
            if 'conf_from' in data:
                self.conf_from_var.set(data['conf_from'])
            if 'conf_to' in data:
                self.conf_to_var.set(data['conf_to'])
            if 'conf_grid_type' in data:
                self.conf_grid_type.set(data['conf_grid_type'])
            if 'conf_anim' in data:
                for k, v in data['conf_anim'].items():
                    if k in self.conf_anim_entries:
                        self.conf_anim_entries[k].delete(0, tk.END)
                        self.conf_anim_entries[k].insert(0, v)
            if 'conf_ranges' in data:
                for k, v in data['conf_ranges'].items():
                    if k in self.conf_range_entries:
                        self.conf_range_entries[k].delete(0, tk.END)
                        self.conf_range_entries[k].insert(0, v)
            if 'ranges' in data:
                for k, v in data['ranges'].items():
                    if k in self.range_entries:
                        self.range_entries[k].delete(0, tk.END)
                        self.range_entries[k].insert(0, v)
            if 'anim' in data:
                for k, v in data['anim'].items():
                    if k in self.anim_entries:
                        self.anim_entries[k].delete(0, tk.END)
                        self.anim_entries[k].insert(0, v)
            self.status_var.set(f"Задача загружена: {os.path.basename(path)}")
        except Exception as e:
            messagebox.showerror("Ошибка", f"Повреждённый файл: {e}")

    def _restore_session(self):
        if not self.config.save_session:
            return
        try:
            if 'equation' in self.session:
                self.eq_input.delete('1.0', tk.END)
                self.eq_input.insert('1.0', self.session['equation'])
            if 'functions' in self.session:
                self.functions = list(self.session['functions'])
                self._refresh_func_list()
            if 'plot_type' in self.session:
                pt = self.session['plot_type']
                if pt not in ('2d', '3d'):
                    pt = '2d'
                self.plot_type.set(pt)
        except Exception as e:
            log.warning("Сессия не восстановлена: %s", e)

    def _save_session(self):
        if not self.config.save_session:
            return
        try:
            data = {
                'equation': self.eq_input.get('1.0', tk.END).strip(),
                'functions': list(self.functions),
                'plot_type': self.plot_type.get(),
            }
            Session.save(data)
        except Exception as e:
            log.warning("Сессия не сохранена: %s", e)

    def _clear_all_outputs(self):
        for w in (self.eq_output, self.calc_output, self.mat_output):
            try:
                w.delete('1.0', tk.END)
            except Exception:
                pass

    def on_close(self):
        try:
            self.config.complex_mode = bool(self.complex_var.get())
            self.config.show_steps = bool(self.show_steps_var.get())
            try:
                geo = self.root.geometry().split('+')
                size = geo[0].split('x')
                self.config.window_width = int(size[0])
                self.config.window_height = int(size[1])
                if len(geo) >= 3:
                    self.config.window_x = int(geo[1])
                    self.config.window_y = int(geo[2])
            except Exception:
                pass

            try:
                self.config.x_min = float(self.range_entries['x_min'].get())
                self.config.x_max = float(self.range_entries['x_max'].get())
                self.config.y_min = float(self.range_entries['y_min'].get())
                self.config.y_max = float(self.range_entries['y_max'].get())
            except Exception:
                pass

            self._save_session()
            self.config.save()
            self.history.flush()

            try:
                self.plot_manager.stop_animation()
            except Exception:
                pass
            self.plot_manager.clear()
        finally:
            gc.collect()
            self.root.destroy()


def main():
    log.info("=" * 60)
    log.info("Vladik MATEMATIK v7.2 startup")

    splash_photo = None
    try:
        splash_photo = show_splash(duration_ms=2500)
    except Exception as e:
        log.exception("Splash error: %s", e)

    root = tk.Tk()
    root.withdraw()

    if os.path.exists(ICON_ICO):
        try:
            root.iconbitmap(ICON_ICO)
        except Exception:
            pass

    root._splash_photo = splash_photo

    app = VladikGUI(root)  # noqa

    root.deiconify()
    root.lift()
    try:
        root.attributes('-topmost', True)
        root.after(200, lambda: root.attributes('-topmost', False))
    except Exception:
        pass
    root.focus_force()

    root.mainloop()


if __name__ == "__main__":
    try:
        mp.freeze_support()
    except Exception:
        pass
    main()