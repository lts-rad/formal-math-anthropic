import QL.MLKEMn256.SmallJ.VecNatRunner

namespace QL.MLKEMn256

local elab "priv_xdata% " base:ident rest:ident* : term => do
  let n := rest.foldl (fun acc id => acc.str id.getId.eraseMacroScopes.toString)
    (base.getId.eraseMacroScopes.num 0)
  return Lean.mkConst n

local macro "d3_smallJ" : term =>
  `(QL.Named.MinimalKEM.QL.OracularTold.withoutFirstRow.xdata
    (priv_xdata% QL.Named.MLKEMSmallJ.QL.priv.QL.MLKEMn256.MLKEMSmallJEndToEnd QL MLKEMn256 oracular_smallJKeyText1024 xdata))

def s_d3_sim1 : VecNatSummary :=
  { bits := 305367888249411887329014032309, width := 10,
    degs := [997076753522322, 997076753522322, 997076753522322, 997076753522322, 997076753522322,
             997076753522322, 997076753522322, 997076753522322, 997076753522322, 997076753522322],
    tails := [997076753522322, 997076753522322, 997076753522322, 997076753522322, 997076753522322,
              997076753522322, 997076753522322, 997076753522322, 997076753522322, 997076753522322],
    count := 256, tiers := 3 }

def s_d3_simK : VecNatSummary :=
  { bits := 305367888249226102440405077077, width := 3,
    degs := [997076753522322, 997076753522322, 997076753522322],
    tails := [997076753522322, 997076753522322, 997076753522322], count := 256, tiers := 3 }

def s_d3_small : VecNatSummary :=
  { bits := 1051299077, width := 8,
    degs := [1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175],
    tails := [1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175], count := 256, tiers := 3 }

def s_d3_asks : VecNatSummary :=
  { bits := 1723310947824, width := 5,
    degs := [2155758, 2155758, 2155758, 2155758, 2155758],
    tails := [2155758, 2155758, 2155758, 2155758, 2155758], count := 256, tiers := 3 }

def s_d3_events : VecNatSummary :=
  { bits := 778816178039683, width := 5,
    degs := [947411944, 947411944, 947411944, 947411944, 947411944],
    tails := [947411944, 947411944, 947411944, 947411944, 947411944], count := 256, tiers := 3 }

def s_d3_qpoly : VecNatSummary :=
  { bits := 6331724, width := 1, degs := [3], tails := [3], count := 256, tiers := 3 }

def s_d3_qbd : VecNatSummary :=
  { bits := 725570, width := 1, degs := [1], tails := [1], count := 256, tiers := 3 }

set_option Elab.async false in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem comp_d3_bounds :
    VecNatPolLe d3_smallJ.1.1.1.2.1   s_d3_sim1 ∧
    VecNatPolLe d3_smallJ.1.1.1.2.2.1 s_d3_simK ∧
    VecNatPolLe d3_smallJ.1.1.2       s_d3_small ∧
    VecNatPolLe d3_smallJ.1.2.1       s_d3_asks ∧
    VecNatPolLe d3_smallJ.1.2.2.2     s_d3_events ∧
    VecNatPolLe d3_smallJ.2.1.2       s_d3_qpoly ∧
    VecNatPolLe d3_smallJ.2.2         s_d3_qbd := by
  prove_vecnat_pol_conj [] []

end QL.MLKEMn256
