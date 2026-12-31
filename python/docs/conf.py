"""The documentation of FormalRV: `sphinx-build -W python/docs OUT`.

The guides are written here.  The references are the documents of the repository, see
`_ext/documents.py`, and the Python API comes from the docstrings.
"""

import re
import sys
from pathlib import Path

import tomllib

HERE = Path(__file__).parent
sys.path.insert(0, str(HERE / "_ext"))

project = "FormalRV"
author = "John Zhuoyang Ye, Xiaodi Wu, Jens Palsberg"
copyright = f"2026, {author}"
release = tomllib.loads((HERE.parent / "pyproject.toml").read_text())["project"]["version"]
version = release

extensions = [
    "myst_parser",
    "sphinx.ext.autodoc",
    "sphinx.ext.napoleon",
    "sphinx.ext.intersphinx",
    "sphinx_copybutton",
    "sphinx_design",
    "documents",
    "live",
]
exclude_patterns = ["_build", "recorded"]
templates_path = ["_templates"]
nitpicky = False

myst_enable_extensions = ["colon_fence", "deflist", "dollarmath", "attrs_inline"]
myst_heading_anchors = 4
intersphinx_mapping = {"python": ("https://docs.python.org/3", None)}

autodoc_member_order = "bysource"
autodoc_typehints = "signature"
autodoc_typehints_format = "short"
autodoc_class_signature = "mixed"
default_role = "code"
autodoc_default_options = {"members": True, "show-inheritance": False}
python_use_unqualified_type_names = True
add_module_names = False
copybutton_exclude = ".linenos, .gp, .go"

html_theme = "pydata_sphinx_theme"
html_title = "FormalRV"
html_baseurl = "https://yezhuoyang.github.io/FormalRV/"
html_static_path = ["_static"]
html_css_files = ["formalrv.css"]
html_js_files = [("live.js", {"defer": "defer"})]
html_favicon = "_static/icon.svg"
html_show_sourcelink = False
html_copy_source = False
html_last_updated_fmt = None
html_context = {
    "github_user": "yezhuoyang",
    "github_repo": "FormalRV",
    "github_version": "main",
    "doc_path": "python/docs",
    "default_mode": "light",
}
html_theme_options = {
    "logo": {
        "image_light": "_static/logo-light.svg",
        "image_dark": "_static/logo-dark.svg",
        "alt_text": "FormalRV",
    },
    "navbar_align": "left",
    "header_links_before_dropdown": 6,
    "navbar_end": ["release", "theme-switcher", "navbar-icon-links"],
    "icon_links": [
        {
            "name": "GitHub",
            "url": "https://github.com/yezhuoyang/FormalRV",
            "icon": "fa-brands fa-github",
        },
        {
            "name": "PyPI",
            "url": "https://pypi.org/project/formalrv/",
            "icon": "fa-brands fa-python",
        },
        {"name": "Website", "url": "https://formalrv.org", "icon": "fa-solid fa-globe"},
    ],
    "use_edit_page_button": True,
    "secondary_sidebar_items": ["page-toc", "edit-this-page"],
    "show_toc_level": 2,
    "navigation_with_keys": False,
    "footer_start": ["copyright"],
    "footer_end": [],
    "pygments_light_style": "a11y-high-contrast-light",
    "pygments_dark_style": "a11y-high-contrast-dark",
}
html_sidebars = {"index": []}


def as_markup(app, what, name, thing, options, lines: list[str]) -> None:
    """Read a docstring, which is written for a terminal, as markup: kets, and indented code."""
    for i, line in enumerate(lines):
        line = lines[i] = re.sub(r"\|(?=[^|]*⟩)", r"\\|", line)
        if line.endswith(":") and lines[i + 1 : i + 2] == [""]:
            following = next((later for later in lines[i + 1 :] if later), "")
            if indent(following) > indent(line):
                lines[i] = line + ":"


def indent(line: str) -> int:
    """How far a line is indented."""
    return len(line) - len(line.lstrip())


def setup(app) -> None:
    """Register the reading of docstrings."""
    app.connect("autodoc-process-docstring", as_markup)
