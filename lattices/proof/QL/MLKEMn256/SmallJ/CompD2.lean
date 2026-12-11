import QL.MLKEMn256.SmallJ.VecNatRunner

namespace QL.MLKEMn256

local elab "priv_xdata% " base:ident rest:ident* : term => do
  let n := rest.foldl (fun acc id => acc.str id.getId.eraseMacroScopes.toString)
    (base.getId.eraseMacroScopes.num 0)
  return Lean.mkConst n

local macro "d2_smallJ" : term =>
  `(QL.Named.MinimalKEM.QL.OracularTold.withoutFirstRow.xdata
    (priv_xdata% QL.Named.MLKEMSmallJ.QL.priv.QL.MLKEMn256.MLKEMSmallJEndToEnd QL MLKEMn256 oracular_smallJKeyText768 xdata))

def s_d2_sim1 : VecNatSummary :=
  { bits := 305367888249410277306233204969, width := 10,
    degs := [997076753522322, 997076753522322, 997076753522322, 997076753522322, 997076753522322,
             997076753522322, 997076753522322, 997076753522322, 997076753522322, 997076753522322],
    tails := [997076753522322, 997076753522322, 997076753522322, 997076753522322, 997076753522322,
              997076753522322, 997076753522322, 997076753522322, 997076753522322, 997076753522322],
    count := 256, tiers := 3 }

def s_d2_simK : VecNatSummary :=
  { bits := 305367888249224492417624249737, width := 3,
    degs := [997076753522322, 997076753522322, 997076753522322],
    tails := [997076753522322, 997076753522322, 997076753522322], count := 256, tiers := 3 }

def s_d2_small : VecNatSummary :=
  { bits := 1051296573, width := 8,
    degs := [1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175],
    tails := [1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175], count := 256, tiers := 3 }

def s_d2_asks : VecNatSummary :=
  { bits := 1723307475146, width := 5,
    degs := [2155758, 2155758, 2155758, 2155758, 2155758],
    tails := [2155758, 2155758, 2155758, 2155758, 2155758], count := 256, tiers := 3 }

def s_d2_events : VecNatSummary :=
  { bits := 778814648216701, width := 5,
    degs := [947411944, 947411944, 947411944, 947411944, 947411944],
    tails := [947411944, 947411944, 947411944, 947411944, 947411944], count := 256, tiers := 3 }

def s_d2_qpoly : VecNatSummary :=
  { bits := 6331724, width := 1, degs := [3], tails := [3], count := 256, tiers := 3 }

def s_d2_qbd : VecNatSummary :=
  { bits := 725570, width := 1, degs := [1], tails := [1], count := 256, tiers := 3 }

set_option Elab.async false in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem comp_d2_bounds :
    VecNatPolLe d2_smallJ.1.1.1.2.1   s_d2_sim1 ∧
    VecNatPolLe d2_smallJ.1.1.1.2.2.1 s_d2_simK ∧
    VecNatPolLe d2_smallJ.1.1.2       s_d2_small ∧
    VecNatPolLe d2_smallJ.1.2.1       s_d2_asks ∧
    VecNatPolLe d2_smallJ.1.2.2.2     s_d2_events ∧
    VecNatPolLe d2_smallJ.2.1.2       s_d2_qpoly ∧
    VecNatPolLe d2_smallJ.2.2         s_d2_qbd := by
  prove_vecnat_pol_conj [] []

end QL.MLKEMn256
