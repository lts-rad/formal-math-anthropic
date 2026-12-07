import html

W, H = 1280, 1444

DONE = dict(fill="#DCFCE7", stroke="#16A34A", badge_bg="#BBF7D0", badge_fg="#166534", label="DONE")
PROG = dict(fill="#FEF3C7", stroke="#D97706", badge_bg="#FDE68A", badge_fg="#92400E", label="IN PROGRESS")
TODO = dict(fill="#FFFFFF", stroke="#94A3B8", badge_bg="#F1F5F9", badge_fg="#475569", label="READY", dash="7 5")
RISK = dict(fill="#FEE2E2", stroke="#DC2626", badge_bg="#FECACA", badge_fg="#991B1B", label="RISK")
GATE = dict(fill="#DBEAFE", stroke="#1D4ED8", badge_bg="#BFDBFE", badge_fg="#1E40AF", label="PROVED / INPUTS OPEN")

boxes = []


def box(i, x, y, w, h, st, title, lines, badge=None):
    boxes.append(dict(id=i, x=x, y=y, w=w, h=h, st=st, title=title, lines=lines, badge=badge))


LX, LW = 40, 576
RX, RW = 664, 576
FW = 1200

# Band 0: Goal
box(
    "goal", LX, 96, FW, 96, GATE,
    "GOAL — Solution/MLKEMConcrete.lean : ConcreteMLKEM512 / 768 / 1024",
    [
        "PaperDefs/P01/MLKEMConcrete.lean:  ∃ program (T Q S : ℕ),",
        "   Uses (ar.withCoin [256, p.rank]) {time := T, qubits := Q, space := S, queries := 0}",
        "   ∧ SolvesAllInstancesButFraction (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6))",
    ],
    badge="SYMBOLIC PROVED • 2^C READY",
)

# Band 1: Verified starting point
box(
    "sol", LX, 236, LW, 98, DONE,
    "Solution/MLKEMConcrete.lean (+ comparator, nanoda)",
    [
        "smallJKeyFinder_uses_and_solves → ML-KEM-512 / 768 / 1024",
        "T = Q = S = 2 ^ (smallJKeyFinderExponent * 64), queries := 0",
        "Passes comparator + nanoda (symbolic exponent; ready to lift ≤ 2^C)",
    ],
    badge="DONE ✓",
)

box(
    "named", RX, 236, RW, 98, DONE,
    "proof/QL/Named/MLKEMSmallJ.lean (#named / Extract)",
    [
        "smallJKeyFinder : Minimal.QuantumProgram (closed, unitary, 0 queries)",
        "smallJKeyFinderExponent := Named.after smallJKeyFinderData = data.2",
        "5,099 QL.Named.* defs; 104k polNodes in data.1.a (0 sorry)",
    ],
    badge="DONE ✓",
)

# Band 2: Ready for instantiation & final gate
box(
    "verify", LX, 382, LW, 100, TODO,
    "Final Verification & Publication",
    [
        "lake build Solution.MLKEMConcrete; comparator; nanoda",
        "#print axioms = [propext, Classical.choice, Quot.sound]",
        "Commit & push mathology once concrete 2^C literals land",
    ],
    badge="READY",
)

box(
    "concrete", RX, 382, RW, 112, TODO,
    "MLKEMSmallJConcreteExp.lean → Concrete Uses",
    [
        "Instantiate ExpBridge._le at concrete (D, E₁, E₂) ⇒ exponent ≤ 2 ^ C",
        "At the present caps C = expBoundLog 10⁹ 10⁹ 10⁹ = 1,000,000,022",
        "⇒ literal is the NESTED power 2 ^ (2^1000000022 · 64); ~3·10⁸ digits if expanded",
        "Lift Uses / SolvesAllInstancesButFraction in Solution/MLKEMConcrete.lean",
    ],
    badge="READY",
)

# Band 3: Proved bignum-free bridge & linear reduction
box(
    "bound", LX, 530, LW, 114, DONE,
    "MLKEMTextSizeBound + MLKEMSmallJBound",
    [
        "textSize_le_of_depth_le, textSize_size_le_of_depth, timeCoef_250_1_size_le",
        "smallJKeyFinderExponent_le_of_bounds : (D, A₁, A₂) ⇒ linear bound on exp",
        "Eliminates ShareCommon/HashMap and removes 2^D from arithmetic",
        "0 sorry, lake build green",
    ],
    badge="DONE ✓",
)

box(
    "expbridge", RX, 530, RW, 114, DONE,
    "SmallJ/ExpBridge.lean (bignum-free 2^C bridge)",
    [
        "smallJKeyFinderExponent_le_two_pow_of_log_bounds / _le",
        "Closed-form expBoundLog D E₁ E₂ (no 2^E materialization in kernel)",
        "Standard axioms only; verified at E = 10⁹",
        "0 sorry, lake build green",
    ],
    badge="DONE ✓",
)

# Band 4: Running in Lean kernel (yellow ~90%)
box(
    "d_bound", LX, 696, LW, 118, PROG,
    "D = treeDepth (hosted data.1.code) ≤ D",
    [
        "MLKEMSmallJDepthBound.lean — target treeDepth (hosted …code) ≤ 10⁹",
        "Proved by prove_smallJ_depth_fast (SmallJ/FastRunner.lean), relaunched 19:13",
        "Peels named projections; encoder leaves priced by bit width (n.size + 1)",
        "NOT ACCEPTED YET: no fresh olean (14:52 artifact, source 19:12); ~9 GB RSS in kernel",
    ],
    badge="KERNEL ~90%",
)

box(
    "a_bounds", RX, 696, RW, 118, PROG,
    "A₁ ≤ 2^E₁,  A₂ ≤ 2^E₂  —  SmallJ/ABounds.lean",
    [
        "SmallJ/ABounds.lean — asks E₁ = E₂ = 10⁹ via prove_smallJ_nat_pow_pair_fast",
        "Bounds data.1.a.1 = Tier.bits (Pol.flat polE) ≤ 2^E₁ and data.1.a.2 ≤ 2^E₂",
        "Single-pass LogPolLe certificate with zero GMP bignums",
        "NOT ACCEPTED YET: the module has never produced an olean (build pending)",
    ],
    badge="KERNEL ~90%",
)

# Band 5: Native-compiled DAG evaluators & depth engine (DONE, green)
box(
    "depth_core", LX, 866, LW, 118, DONE,
    "SmallJ/DepthCore.lean + DepthBoundaries.lean",
    [
        "Call-by-need whnfCBN; 13 rfl hot-.xdata shortcuts; O(N) wrapLiveBindings",
        "td_enc_finset_fin_of_size for encoded finite-set depth bounds",
        "Log-scale parametric boundaries: un_const, un_pow, pol_val, unary_dgsPars,",
        "Ctx.Unary.{of_sz,ext,cons,sub}, Ctx.Three.binary; + PolExtStep, PolUnaryBases",
    ],
    badge="DONE ✓",
)

box(
    "pol_eval", RX, 866, RW, 118, DONE,
    "SmallJ/PolEval.lean (supersedes prove_pol_le)",
    [
        "Native-compiled PolEvalMeta; FastRunner drives the O(L) *_fast tactics",
        "Single-pass walk over 104k polNodes in ~12.5 s (zero oracle decisions)",
        "Handles Const.Ca ≤ 2^880, 2^b, Prod.rec, Thunk.get, un_const, Ctx.Unary.ext",
        "Emits LogPolLe / LogSubstLe proof terms directly (0 sorry, lake build green)",
    ],
    badge="DONE ✓",
)

# Band 6: Bignum-free log engine & scalar cap foundations (DONE, green)
box(
    "tight_log", LX, 1036, LW, 118, DONE,
    "SmallJ/Tight.lean + LogTight.lean (was Pol.subst)",
    [
        "Per-tier Monomial.room := 256 length caps; O(1) tSubstMonCap",
        "All 6 compositional SubstLe combinators proved (supersedes Pol.subst 60%)",
        "Bignum-free LogPolLe / LogSubstLe tracking (eb, width, ed, count, tiers)",
        "Factor.lead < 2^16 invariant eliminates ~190k-bit GMP bignum blowup",
    ],
    badge="DONE ✓",
)

box(
    "smallj_base", RX, 1036, RW, 118, DONE,
    "SmallJ/Caps → Tier → Pol → Power → Subst → Summary",
    [
        "MLKEMSmallJPolBound + MLKEMSmallJPolOps façade (0 sorry, lake build green)",
        "Side-condition-free PolSummary API: add/max/mul/pow/power/lg/ite/min/shift",
        "SubstLe / RecallLe, maxPower, prodCap; PolChainTest (104-digit decide check)",
        "PolFuel + PolLemmas + DAGEval (exact 512 benchmark: bits = 627, deg = 36)",
    ],
    badge="DONE ✓",
)

# Band 7: Measured risks / constraints (RED)
box(
    "risks", LX, 1182, FW, 194, RISK,
    "Measured risks / constraints",
    [
        "(1) Direct #eval hangs >20 min (100% CPU, 5.6 GB RSS, no value) → replaced by compositional LogPolLe / LogSubstLe DAG engine",
        "    (SmallJ/PolEval.lean walks all 104k polNodes in ~12.5 s with zero oracle decisions and 0 sorry).",
        "(2) Raw TightPolLe accumulated ~190k-bit GMP bignums across chained Pol.subst → solved by LogPolLe (eb, ed < 10⁶, Factor.lead < 2¹⁶,",
        "    zero GMP bignums during both elaboration and kernel checking).",
        "(3) Final certificate uses the closed 2^C form via SmallJ/ExpBridge.lean (bridge LEMMA proved, 0 sorry, std axioms): no decimal expansion",
        "    of 2^E is ever materialized in the Lean kernel.",
        "(4) Current runtime bottleneck: Lean kernel checking ~450k-let proof terms (~9 GB RSS with -M 32GB) in MLKEMSmallJDepthBound.lean",
        "    and SmallJ/ABounds.lean; if needed, top-level certificates can be split into smaller private sub-theorems.",
        "(5) 10⁹ is a ROUND TARGET, not a measurement: C ≈ max(E₁,E₂) + 22, so tightening E₁,E₂ to the",
        "    values the engine itself computes is the follow-up; D enters only through (25·D).size ≈ 35 bits.",
    ],
    badge="CONSTRAINTS",
)

pos = {b["id"]: b for b in boxes}

out = []
out.append(
    f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" '
    'font-family="-apple-system, BlinkMacSystemFont, \'Segoe UI\', Roboto, Helvetica, Arial, sans-serif">'
)
out.append(
    '<defs>'
    '<marker id="ar" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">'
    '<path d="M 0 1 L 10 5 L 0 9 z" fill="#475569"/></marker>'
    '<marker id="arb" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">'
    '<path d="M 0 1 L 10 5 L 0 9 z" fill="#1D4ED8"/></marker>'
    '</defs>'
)
out.append(f'<rect width="{W}" height="{H}" fill="#F8FAFC"/>')

# Header banner
out.append(f'<rect x="32" y="20" width="{W - 64}" height="58" rx="12" fill="#0F172A"/>')
out.append(
    f'<text x="{W // 2}" y="47" text-anchor="middle" fill="#FFFFFF" font-size="19" font-weight="700">'
    'Concretization data flow: from verified symbolic certificate to concrete 2^C Uses literals</text>'
)
out.append(
    f'<text x="{W // 2}" y="67" text-anchor="middle" fill="#94A3B8" font-size="12.5">'
    'branch mathology • HEAD 6292ac5 • engine oleans green 19:13, #D/#A still working-tree only • every green box is 0 sorry &amp; lake build green</text>'
)


def draw_label(x, y, text, color="#334155"):
    w = max(36, int(len(text) * 6.5 + 18))
    out.append(
        f'<rect x="{x - w / 2:.1f}" y="{y - 10.5:.1f}" width="{w}" height="16" rx="4" '
        f'fill="#F8FAFC" stroke="#E2E8F0" stroke-width="0.8"/>'
    )
    out.append(
        f'<text x="{x:.1f}" y="{y + 1.5:.1f}" text-anchor="middle" font-size="10.8" font-weight="600" '
        f'fill="{color}">{html.escape(text)}</text>'
    )


def draw_v_edge(x1, y1, x2, y2, label="", blue=False, label_pos=None):
    col = "#1D4ED8" if blue else "#475569"
    mk = "arb" if blue else "ar"
    my = (y1 + y2) / 2
    out.append(
        f'<path d="M {x1:.0f} {y1:.0f} C {x1:.0f} {my:.0f} {x2:.0f} {my:.0f} {x2:.0f} {y2:.0f}" '
        f'fill="none" stroke="{col}" stroke-width="1.8" marker-end="url(#{mk})" opacity="0.9"/>'
    )
    if label:
        lx, ly = label_pos if label_pos else ((x1 + x2) / 2, my)
        draw_label(lx, ly, label, "#1E40AF" if blue else "#334155")


def draw_h_edge(x1, y1, x2, y2, label="", blue=False):
    col = "#1D4ED8" if blue else "#475569"
    mk = "arb" if blue else "ar"
    out.append(
        f'<line x1="{x1:.0f}" y1="{y1:.0f}" x2="{x2:.0f}" y2="{y2:.0f}" '
        f'stroke="{col}" stroke-width="1.8" marker-end="url(#{mk})" opacity="0.9"/>'
    )
    if label:
        draw_label((x1 + x2) / 2, y1 - 14, label, "#1E40AF" if blue else "#334155")


# Draw boxes first or edges? Drawing edges first ensures arrowheads land cleanly at box edges,
# and drawing label pills AFTER all edges guarantees labels never get crossed by any stroke.
edge_labels = []


def add_v_edge(src, dst, label="", blue=False, sx=None, dx=None, label_pos=None):
    A, B = pos[src], pos[dst]
    x1 = sx if sx is not None else A["x"] + A["w"] / 2
    x2 = dx if dx is not None else B["x"] + B["w"] / 2
    if A["y"] > B["y"]:
        y1 = A["y"]
        y2 = B["y"] + B["h"] + 2
    else:
        y1 = A["y"] + A["h"]
        y2 = B["y"] - 2
    col = "#1D4ED8" if blue else "#475569"
    mk = "arb" if blue else "ar"
    my = (y1 + y2) / 2
    out.append(
        f'<path d="M {x1:.0f} {y1:.0f} C {x1:.0f} {my:.0f} {x2:.0f} {my:.0f} {x2:.0f} {y2:.0f}" '
        f'fill="none" stroke="{col}" stroke-width="1.8" marker-end="url(#{mk})" opacity="0.9"/>'
    )
    if label:
        lx, ly = label_pos if label_pos else ((x1 + x2) / 2, my)
        edge_labels.append((lx, ly, label, "#1E40AF" if blue else "#334155"))


def add_h_edge(src, dst, blue=False):
    A, B = pos[src], pos[dst]
    y = A["y"] + A["h"] / 2
    if A["x"] < B["x"]:
        x1, x2 = A["x"] + A["w"], B["x"] - 2
    else:
        x1, x2 = A["x"], B["x"] + B["w"] + 2
    col = "#1D4ED8" if blue else "#475569"
    mk = "arb" if blue else "ar"
    out.append(
        f'<line x1="{x1:.0f}" y1="{y:.0f}" x2="{x2:.0f}" y2="{y:.0f}" '
        f'stroke="{col}" stroke-width="1.8" marker-end="url(#{mk})" opacity="0.9"/>'
    )


# 1. Row 6 -> Row 5
add_h_edge("smallj_base", "tight_log")
add_v_edge("tight_log", "depth_core", "LogPolLe bounds", sx=240, dx=240, label_pos=(240, 1010))
add_v_edge("tight_log", "pol_eval", "LogPolLe / LogSubstLe API", sx=460, dx=820, label_pos=(640, 1010))

# 2. Row 5 -> Row 4
add_h_edge("depth_core", "pol_eval")
add_v_edge("depth_core", "d_bound", "whnfCBN + boundary lemmas", sx=220, dx=220, label_pos=(220, 840))
add_v_edge("pol_eval", "d_bound", "prove_smallJ_depth", sx=780, dx=480, label_pos=(630, 840))
add_v_edge("pol_eval", "a_bounds", "prove_smallJ_nat_pow_pair (~12.5 s walk)", sx=980, dx=980, label_pos=(980, 840))

# 3. Row 4 -> Row 3
add_v_edge("d_bound", "bound", "D", sx=220, dx=220, label_pos=(220, 670))
add_v_edge("d_bound", "expbridge", "hD : treeDepth ≤ D", blue=True, sx=460, dx=800, label_pos=(630, 670))
add_v_edge("a_bounds", "expbridge", "hA₁ : a.1 ≤ 2^E₁,  hA₂ : a.2 ≤ 2^E₂", blue=True, sx=990, dx=990, label_pos=(990, 670))

# 4. Row 3 -> Row 2
add_h_edge("bound", "expbridge", blue=True)
add_v_edge("expbridge", "concrete", "expBoundLog D E₁ E₂  ⇒  exp ≤ 2^C", blue=True, sx=952, dx=952, label_pos=(952, 506))

# 5. Row 2 -> Row 1
add_h_edge("concrete", "verify")
add_v_edge("verify", "sol", "gate check", sx=240, dx=240, label_pos=(240, 358))
add_v_edge("concrete", "sol", "lift Uses / Solves along exp ≤ 2^C", blue=True, sx=880, dx=460, label_pos=(670, 358))

# 6. Row 1 -> Row 0 (GOAL)
add_h_edge("named", "sol")
add_v_edge("sol", "goal", "symbolic PROVED  →  concrete 2^C Uses literals", blue=True, sx=328, dx=328, label_pos=(328, 214))

# Outer right rail: named.data.2 -> expbridge (cleanly outside all boxes, x=1260)
out.append(
    '<path d="M 1240 285 L 1260 285 L 1260 587 L 1242 587" '
    'fill="none" stroke="#1D4ED8" stroke-width="1.6" stroke-dasharray="5 3" marker-end="url(#arb)" opacity="0.85"/>'
)
out.append(
    '<text x="1266" y="436" text-anchor="middle" font-size="10.5" font-weight="600" fill="#1E40AF" '
    'transform="rotate(90 1266 436)">data.2 (smallJKeyFinderExponent)</text>'
)

# Render all boxes
for b in boxes:
    st = b["st"]
    dash = f' stroke-dasharray="{st["dash"]}"' if st.get("dash") else ""
    out.append(
        f'<rect x="{b["x"]}" y="{b["y"]}" width="{b["w"]}" height="{b["h"]}" rx="10" '
        f'fill="{st["fill"]}" stroke="{st["stroke"]}" stroke-width="2"{dash}/>'
    )
    out.append(
        f'<text x="{b["x"] + 14}" y="{b["y"] + 23}" font-size="13" font-weight="700" fill="#0F172A">'
        f'{html.escape(b["title"])}</text>'
    )
    if b["badge"]:
        bw = max(62, int(len(b["badge"]) * 6.8 + 18))
        bx = b["x"] + b["w"] - bw - 12
        by = b["y"] + 9
        out.append(
            f'<rect x="{bx}" y="{by}" width="{bw}" height="20" rx="10" '
            f'fill="{st["badge_bg"]}" stroke="{st["stroke"]}" stroke-width="1"/>'
        )
        out.append(
            f'<text x="{bx + bw / 2:.1f}" y="{by + 13.8:.1f}" text-anchor="middle" font-size="10.5" '
            f'font-weight="700" fill="{st["badge_fg"]}">{html.escape(b["badge"])}</text>'
        )
    yy = b["y"] + 45
    for ln in b["lines"]:
        indent = 18 if ln.startswith("    ") else 0
        out.append(
            f'<text x="{b["x"] + 14 + indent}" y="{yy}" font-size="11.5" fill="#1E293B">{html.escape(ln.lstrip())}</text>'
        )
        yy += 17.5

# Draw edge label pills on top of edges
for lx, ly, label, color in edge_labels:
    draw_label(lx, ly, label, color)

# Legend at bottom
leg = [
    ("DONE (0 sorry, lake build green)", DONE),
    ("RUNNING IN KERNEL (~90%)", PROG),
    ("READY FOR INSTANTIATION (dashed)", TODO),
    ("PROVED / TARGET (blue)", GATE),
    ("MEASURED CONSTRAINT", RISK),
]
x = 40
for t, st in leg:
    dash = f' stroke-dasharray="3 2"' if st.get("dash") else ""
    out.append(
        f'<rect x="{x:.1f}" y="{H - 42}" width="16" height="16" rx="4" '
        f'fill="{st["fill"]}" stroke="{st["stroke"]}" stroke-width="1.5"{dash}/>'
    )
    out.append(f'<text x="{x + 22:.1f}" y="{H - 29}" font-size="12" fill="#334155">{html.escape(t)}</text>')
    x += 36 + len(t) * 6.8

out.append("</svg>\n")
with open("docs/mlkem_concretization_flow.svg", "w") as f:
    f.write("\n".join(out))
print("written docs/mlkem_concretization_flow.svg")
