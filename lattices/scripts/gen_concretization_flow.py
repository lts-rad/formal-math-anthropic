import html

W, H = 1240, 1600

DONE = dict(fill="#DCFCE7", stroke="#16A34A", label="DONE")
PROG = dict(fill="#FEF3C7", stroke="#D97706", label="IN PROGRESS")
TODO = dict(fill="#FFFFFF", stroke="#94A3B8", label="NOT STARTED", dash="6 4")
RISK = dict(fill="#FEE2E2", stroke="#DC2626", label="RISK")
GATE = dict(fill="#DBEAFE", stroke="#1D4ED8", label="PROVED / INPUTS OPEN")

STYLE = {v["label"]: v["stroke"] for v in [DONE, PROG, TODO, RISK, GATE]}

boxes = []
# id -> (x, y, w, h, style, title, [lines], pct)
def box(i, x, y, w, h, st, title, lines, pct=None):
    boxes.append(dict(id=i, x=x, y=y, w=w, h=h, st=st, title=title, lines=lines, pct=pct))

LX, LW = 40, 560
RX, RW = 640, 560

# Row 0: goal
box("goal", LX, 96, 1160, 92, GATE,
    "GOAL — Solution/MLKEMConcrete.lean : ConcreteMLKEM512 / 768 / 1024",
    ["PaperDefs/P01/MLKEMConcrete.lean:  ∃ program (T Q S : ℕ),",
     "   Uses (ar.withCoin [256, p.rank]) {time := T, qubits := Q, space := S, queries := 0}",
     "   ∧ SolvesAllInstancesButFraction (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6))"],
    "proved with SYMBOLIC literals; decimal literals OPEN")

box("sol", LX, 214, LW, 74, DONE,
    "Solution/MLKEMConcrete.lean  (+ Challenge, comparator-mlkem-concrete.json, nanoda)",
    ["smallJKeyFinder_uses_and_solves  →  3 parameter sets,",
     "T = Q = S = 2 ^ (smallJKeyFinderExponent * 8 ^ 2), queries := 0",
     "(blue: kernel-proved, but the certificate literals are still symbolic)"])

box("named", RX, 214, RW, 74, DONE,
    "proof/QL/Named/MLKEMSmallJ.lean  (#named / QL.Extract verified)",
    ["smallJKeyFinder : Minimal.QuantumProgram   (closed, unitary, no oracle)",
     "smallJKeyFinderExponent := Named.after smallJKeyFinderData = data.2"])

box("gate", RX, 314, RW, 96, GATE,
    "MLKEMSmallJBound :: smallJKeyFinderExponent_le_of_bounds",
    ["needs (hD : treeDepth (hosted data.1.code) ≤ D),",
     "  (hA1 : data.1.a.1 ≤ A₁), (hA2 : data.1.a.2 ≤ A₂)",
     "⇒ exp ≤ 25*(D + …) + … + 4*(24*A₁ + 3537*(48*A₂+48))"],
    "proved; inputs D, A₁, A₂ still open")

box("d", LX, 314, LW, 96, PROG,
    "D = treeDepth (hosted smallJKeyFinderData.1.code)   — MLKEMSmallJDepthBound.lean",
    ["MODULE NOW BUILDS (was: did not build): measure, bridge lemmas, prove_tree_depth / _at W.",
     "The `List.brecOn.go` node was NOT a walker gap — it is the Nat encoder boundary",
     "(instEncNat = enc n.bits, instEncList = BinaryTree.list (List.map enc l)).",
     "Bridge: treeDepth t < t.size, leafCount a = (enc a).size, leafCount_le_of_le ⇒ depth ≤ 2W+1.",
     "Unresolved `ite` guards bounded branch-wise; opaque subtrees become HYPOTHESES, not admits.",
     "OPEN: encoder widths are Pol-derived ⇒ D is conditional on A₁, A₂; whnf budget to size up."], 78)

box("textsize", LX, 414, LW, 74, DONE,
    "MLKEMTextSizeBound.lean  (feeds D → exponent)",
    ["textSize_le_of_depth_le, textSize_size_le_of_depth, timeCoef_250_1_size_le"])

box("a12", LX, 514, 1160, 82, PROG,
    "A₁ = data.1.a.1 = Tier.bits (Pol.flat polE)      A₂ = data.1.a.2",
    ["polE is a DAG-built Pol over PBd.const / add / mul / max / Timed.le / Feas.* / oracular_either,",
     "i.e. exactly the L1–L4 layers that the whnf evaluator reaches; unresolved `Pol.isOne` conditions",
     "are harmless for BOUNDS (they become PolLe.mono_max_* joins)"], 15)

box("polbound", LX, 622, LW, 108, DONE,
    "MLKEMSmallJPolBound.lean  (scalar PolSummary API, committed)",
    ["factor_bits_above/max/add/mul/pow_le, MonoLe, mono_put/closest/absorb/sorted/prune/union_le",
     "TierLe, PolLe, tier_add_le, PolLe.flat_bits_le, PolLe.flat_deg_le, PolLe.mono_max_left/right"])

box("polops", RX, 622, RW, 108, DONE,
    "SmallJ/Caps.lean  →  SmallJ/Tier.lean  →  SmallJ/Pol.lean   (refactor of MLKEMSmallJPolOps)",
    ["Caps   : putStep M = 3M+3, putIter, passCap, joinCap(0..6), mulCap  (pure ℕ)",
     "Tier   : MTierLe + cede/add/max/mul/pow/shift, mono_products, length_flatMap",
     "Pol    : mpol_put/pass/join/sum/pair, PolLe.of_add/of_max/of_mul/of_pow/of_min/of_one/map/ite",
     "MLKEMSmallJPolOps.lean is now a 20-line re-export façade (lake build green, 0 sorry)"])

box("summary", RX, 746, RW, 96, DONE,
    "SmallJ/Summary.lean  —  side-condition-free PolSummary API   (NEW)",
    ["safe / join / SummaryLE / PolLe.mono_le  (weakening is first-class, decided by 5 Nat.le)",
     "addCap maxCap mulCapS powCap oneCap iteCap minCap shiftCap : PolSummary → … → PolSummary",
     "PolLe.of_add' … of_min' : PolLe P s → PolLe Q t → PolLe (P ⊕ Q) (opCap s t)  — NO hypotheses",
     "the invariant (bits = count ≥ 4, tiers ≥ 1) is carried by the cap functions, not the caller"])

box("missingops", RX, 858, RW, 96, PROG,
    "Remaining Summary ops: Pol.power, Pol.lg, Pol.subst  (current critical-path gap)",
    ["needed because the witness Pol is built by PBd.lg / PBd.of_bounds (d.subst σ) / PBd.succ_pow,",
     "and Tier.power needs Tier.parts (length ≤ |a| ✓, members ⊆ a ∪ {digits, 0} ✓)",
     "+ Monomial.maximal (= foldr put, length-preserving ✓) + substMon/largest/table/recall",
     "5611-constant reachability probe of smallJKeyFinderData: QL.Pol.{subst,substMon,recall,power,lg,pow}"], 20)

box("chaintest", RX, 1094, RW, 66, DONE,
    "MLKEMSmallJPolChainTest.lean  (end-to-end chain check)",
    ["Two routes verified: squared-summary lemmas, and 3 façade calls with no side conditions;",
     "⇒ 104-digit decimal bound on Tier.bits (Pol.flat ·), `decide`-checked, standard axioms"])
box("fueldag", LX, 756, LW, 108, DONE,
    "MLKEMSmallJPolFuel.lean + MLKEMSmallJPolLemmas.lean + MLKEMSmallJDAGEval.lean",
    ["Fuel mirror of every Pol op; pol_*_eq transport lemmas",
     "prove_nat_eq kernel-proof tactic (fixed: wrapDefBindings, whnfDefeq literal loop, recall check)",
     "exact 512 p_time benchmark: bits = 627, deg = 36  (512-node subset)"])

box("eval", RX, 970, RW, 108, TODO,
    "prove_pol_le — bound-emitting DAG evaluator",
    ["NEXT MAJOR BUILD. Walks the a.1 / a.2 spine, threading ONE PolSummary",
     "and calling only the SmallJ/Summary ops (of_add' … of_subst'), then",
     "PolLe.flat_bits_le / flat_deg_le give A₁, A₂.  0 oracle decisions, no sorry."])

box("mono", LX, 890, LW, 90, DONE,
    "MLKEMSmallJMono.lean + MLKEMSmallJMSum.lean  (committed d0ed4e8, 0 sorry)",
    ["PowerLe = ⟨lin ≤, deg ≤⟩, monoAt, MonoVecLe, MSummary, MTierLe, MPolLe,",
     "length_put/absorb/sorted/prune/union/products_le"])

box("join", LX, 1006, LW, 90, PROG,
    "MLKEMSmallJJoin.lean  — per-coordinate tightening (PARKED, optional)",
    ["tier add/max/cede/mul facts ✓; put/join/sum caps being re-derived",
     "Not required: scalar caps already give writable decimals"], 40)

box("concrete", LX, 1186, 1160, 96, TODO,
    "MLKEMSmallJConcreteExp.lean  →  decimal literals  →  Solution/MLKEMConcrete.lean",
    ["instantiate smallJKeyFinderExponent_le_of_bounds at (D, A₁, A₂); norm_num the RHS to a decimal E;",
     "rewrite the certificate as { time := 2 ^ (E * 64), qubits := 2 ^ (E * 64), space := 2 ^ (E * 64), queries := 0 }",
     "and lift Uses / SolvesAllInstancesButFraction along exponent ≤ E (monotonicity). 0%"], 0)

box("verify", LX, 1308, 1160, 74, TODO,
    "Final verification + publication",
    ["lake build Solution.MLKEMConcrete; comparator comparator-mlkem-concrete.json; nanoda;",
     "#print axioms = [propext, Classical.choice, Quot.sound]; commit; push mathology (9f565ac.. unpushed)"], 0)

box("risks", LX, 1408, 1160, 122, RISK,
    "Measured risks / constraints",
    ["(1) `#eval` of a.1, a.2 and smallJKeyFinderExponent: 100% CPU, flat 5.6 GB RSS, no value after 22–25 min",
    "     → exact-value route is dead; only compositional BOUND proofs are viable.",
     "    (one earlier 'timeout' was lake lock contention: 0.34 s CPU in 150 s wall — not a computation)",
     "(2) The bound is LINEAR in A₁, A₂, so 2^(64*E) has ~1.9*E decimal digits: the time literal must",
     "    stay the closed power 2 ^ (E * 64); only E itself is written out as a decimal.",
     "(3) D is the CHEAP input: it enters as 25·(D + (2D+8).size + 2), so D = 2^20 costs exactly",
     "    26,215,000 in the exponent — about a fifth of the A₂ term at A₂ = 195. textSize_size_le_of_depth",
     "    already removes 2^D from the arithmetic.  (hosted c ≤ max 15 (treeDepth c) + 2: circ = 12.)",
     "(4) Alternative certificate if nested `let`s check poorly: per-subtree private theorems, or",
     "    QL.Heap / Heap.Ordered.tree_cell / Packed.Fits (induction gives treeDepth ≤ p) + share_spec —",
     "    that route still needs a bound on the heap length, which the 5,093 .xdata defs do not give."])

edges = [
    ("gate", "goal", "exponent ≤ E  ⇒  decimal literals"),
    ("sol", "goal", ""),
    ("named", "sol", ""),
    ("named", "gate", "data.2"),
    ("d", "gate", "D"),
    ("summary", "d", "encoder widths / opaque subtrees ⇒ hypotheses from A₁, A₂"),
    ("a12", "gate", "A₁, A₂"),
    ("textsize", "d", ""),
    ("textsize", "gate", ""),
    ("polbound", "polops", ""),
    ("polops", "summary", "squared summaries"),
    ("missingops", "summary", "of_power' / of_lg' / of_subst'"),
    ("summary", "eval", "the only API the fold calls"),
    ("fueldag", "eval", ""),
    ("eval", "a12", "prove a.1 ≤ A₁, a.2 ≤ A₂"),
    ("summary", "chaintest", "verified on a real Pol"),
    ("polops", "a12", "PolLe bounds"),
    ("mono", "join", ""),
    ("chaintest", "concrete", "decimal caps verified"),
    ("concrete", "gate", ""),
    ("verify", "concrete", ""),
]

pos = {b["id"]: b for b in boxes}
out = []
out.append(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" '
           'font-family="-apple-system, BlinkMacSystemFont, \'Segoe UI\', Roboto, Helvetica, Arial, sans-serif">')
out.append('<defs><marker id="ar" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" '
           'orient="auto-start-reverse"><path d="M 0 1 L 10 5 L 0 9 z" fill="#475569"/></marker>'
           '<marker id="arb" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" '
           'orient="auto-start-reverse"><path d="M 0 1 L 10 5 L 0 9 z" fill="#4338CA"/></marker></defs>')
out.append(f'<rect width="{W}" height="{H}" fill="#F8FAFC"/>')
out.append(f'<rect x="32" y="24" width="{W-64}" height="56" rx="12" fill="#0F172A"/>')
out.append(f'<text x="{W//2}" y="50" text-anchor="middle" fill="#FFFFFF" font-size="19" font-weight="700">'
           'Concretization data flow: from the verified symbolic certificate to decimal Uses literals</text>')
out.append(f'<text x="{W//2}" y="70" text-anchor="middle" fill="#94A3B8" font-size="12.5">'
           'branch mathology • HEAD 4be0ad1 (9f565ac, d0ed4e8, 4be0ad1 unpushed) • every box below is 0 sorry unless noted</text>')

# legend
leg = [("DONE  (kernel-verified, committed)", DONE), ("IN PROGRESS  (partial %)", PROG),
       ("NOT STARTED  (white, dashed)", TODO), ("PROVED / INPUTS OPEN  (blue)", GATE),
       ("RISK / MEASURED BLOCKER", RISK)]
x = 40
for i, (t, st) in enumerate(leg):
    out.append(f'<rect x="{x}" y="{H-52}" width="16" height="16" rx="4" fill="{st["fill"]}" stroke="{st["stroke"]}"/>')
    out.append(f'<text x="{x+22}" y="{H-39}" font-size="12.5" fill="#334155">{html.escape(t)}</text>')
    x += 30 + len(t) * 6.6

def center(b):
    return (b["x"] + b["w"] / 2, b["y"] + b["h"] / 2)

for (a, bb, lab) in edges:
    A, B = pos[a], pos[bb]
    ax, ay = center(A); bx, by = center(B)
    # connect bottom->top or top->bottom
    if A["y"] > B["y"]:
        p1 = (ax, A["y"]); p2 = (bx, B["y"] + B["h"])
    else:
        p1 = (ax, A["y"] + A["h"]); p2 = (bx, B["y"])
    col = "#1D4ED8" if (a == "gate" or bb == "gate") else "#475569"
    mk = "arb" if col == "#1D4ED8" else "ar"
    my = (p1[1] + p2[1]) / 2
    out.append(f'<path d="M {p1[0]:.0f} {p1[1]:.0f} C {p1[0]:.0f} {my:.0f} {p2[0]:.0f} {my:.0f} {p2[0]:.0f} {p2[1]:.0f}" '
               f'fill="none" stroke="{col}" stroke-width="1.7" marker-end="url(#{mk})" opacity="0.85"/>')
    if lab:
        out.append(f'<text x="{(p1[0]+p2[0])/2 + 6:.0f}" y="{my - 3:.0f}" font-size="11" fill="#475569">{html.escape(lab)}</text>')

for b in boxes:
    st = b["st"]
    dash = ' stroke-dasharray="7 5"' if st.get("dash") else ''
    out.append(f'<rect x="{b["x"]}" y="{b["y"]}" width="{b["w"]}" height="{b["h"]}" rx="10" '
               f'fill="{st["fill"]}" stroke="{st["stroke"]}" stroke-width="2"{dash}/>')
    out.append(f'<text x="{b["x"]+14}" y="{b["y"]+21}" font-size="13" font-weight="700" fill="#0F172A">'
               f'{html.escape(b["title"])}</text>')
    yy = b["y"] + 39
    for ln in b["lines"]:
        out.append(f'<text x="{b["x"]+14}" y="{yy}" font-size="11.6" fill="#1E293B">{html.escape(ln)}</text>')
        yy += 16.5
    if isinstance(b["pct"], int):
        out.append(f'<text x="{b["x"]+b["w"]-12}" y="{b["y"]+21}" text-anchor="end" font-size="12" '
                   f'font-weight="700" fill="{STYLE[st["label"]]}">{b["pct"]}%</text>')
    elif isinstance(b["pct"], str):
        out.append(f'<text x="{b["x"]+b["w"]-14}" y="{b["y"]+b["h"]-10}" text-anchor="end" font-size="11.5" '
                   f'font-weight="700" fill="{STYLE[st["label"]]}">{html.escape(b["pct"])}</text>')

out.append('</svg>')
open('docs/mlkem_concretization_flow.svg', 'w').write('\n'.join(out))
print('written')
