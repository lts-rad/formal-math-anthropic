import QL.MLKEMn256.SmallJ.CompD1
import QL.MLKEMn256.SmallJ.CompD2
import QL.MLKEMn256.SmallJ.CompD3

namespace QL.MLKEMn256

local elab "priv_xdata% " base:ident rest:ident* : term => do
  let n := rest.foldl (fun acc id => acc.str id.getId.eraseMacroScopes.toString)
    (base.getId.eraseMacroScopes.num 0)
  return Lean.mkConst n

local macro "up_smallJ" : term =>
  `(QL.Named.Library.Poly.QL.Ctx.Le.of_sz.xdata
    ((QL.Named.Library.Poly.QL.Poly.mk.xdata QL.Named.Library.Closing.QL.Machine.told_n.xdata
        (QL.Named.Library.Poly.QL.Poly.mk.xdata QL.Named.Library.Closing.QL.Machine.told_n.xdata
          QL.Named.Library.Closing.QL.Machine.told_bits.xdata)).1)
    QL.Named.Library.Poly.QL.PBd.sz.xdata)

local macro "d1_smallJ" : term =>
  `(QL.Named.MinimalKEM.QL.OracularTold.withoutFirstRow.xdata
    (priv_xdata% QL.Named.MLKEMSmallJ.QL.priv.QL.MLKEMn256.MLKEMSmallJEndToEnd QL MLKEMn256 oracular_smallJKeyText512 xdata))

local macro "d2_smallJ" : term =>
  `(QL.Named.MinimalKEM.QL.OracularTold.withoutFirstRow.xdata
    (priv_xdata% QL.Named.MLKEMSmallJ.QL.priv.QL.MLKEMn256.MLKEMSmallJEndToEnd QL MLKEMn256 oracular_smallJKeyText768 xdata))

local macro "d3_smallJ" : term =>
  `(QL.Named.MinimalKEM.QL.OracularTold.withoutFirstRow.xdata
    (priv_xdata% QL.Named.MLKEMSmallJ.QL.priv.QL.MLKEMn256.MLKEMSmallJEndToEnd QL MLKEMn256 oracular_smallJKeyText1024 xdata))

local macro "pAns_smallJ" : term =>
  `(QL.Named.End.QL.prompt_answered.xdata
    (QL.Named.Shared.Reports.QL.Oracular.prompt_queried.xdata
      ((priv_xdata% QL.Named.MinimalKEM.QL.priv.QL.Minimal.ToldDegree QL Minimal oracular_either xdata)
        (QL.Named.Library.Poly.QL.Poly.eq.xdata
          (QL.Named.Library.Poly.QL.PolyU.toPoly.xdata QL.Named.Library.Closing.QL.Machine.told_κ.xdata)
          (QL.Named.Library.Poly.QL.Poly.const.xdata (2 : ℕ)))
        (QL.Named.Shared.Reports.QL.Oracular.le.xdata d1_smallJ up_smallJ)
        ((priv_xdata% QL.Named.MinimalKEM.QL.priv.QL.Minimal.ToldDegree QL Minimal oracular_either xdata)
          (QL.Named.Library.Poly.QL.Poly.eq.xdata
            (QL.Named.Library.Poly.QL.PolyU.toPoly.xdata QL.Named.Library.Closing.QL.Machine.told_κ.xdata)
            (QL.Named.Library.Poly.QL.Poly.const.xdata (3 : ℕ)))
          (QL.Named.Shared.Reports.QL.Oracular.le.xdata d2_smallJ up_smallJ)
          (QL.Named.Shared.Reports.QL.Oracular.le.xdata d3_smallJ up_smallJ)))
      QL.Named.Stop.QL.exists_budgeted.xdata
      (@QL.Named.End.QL.Room.of_level.xdata
        (max (max (2 + 2 + 1) (2 * 5 - 1))
          (max (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1))))
        QL.Named.Library.Closing.QL.Machine.told_quasi.xdata)))

def s_pAns_sim1 : VecNatSummary :=
  { bits := 305367888252382755263734524329, width := 5,
    degs := [16950304809879474, 16950304809879474, 16950304809879474, 16950304809879474, 16950304809879474],
    tails := [16950304809879474, 16950304809879474, 16950304809879474, 16950304809879474, 16950304809879474],
    count := 256, tiers := 3 }

def s_pAns_small : VecNatSummary :=
  { bits := 238950885962327766415044671373985868345969375839449132374931917724776912145150510660901008058104027645019470549,
    width := 10,
    degs := List.replicate 10 187880649316776753467872322330017907870956161429809231696417322771039736284844294540165502722244094722858270,
    tails := List.replicate 10 187880649316776753467872322330017907870956161429809231696417322771039736284844294540165502722244094722858270,
    count := 256, tiers := 3 }

def s_pAns_asks : VecNatSummary :=
  { bits := 853, width := 0, degs := [], tails := [], count := 256, tiers := 3 }

def s_pAns_events : VecNatSummary :=
  { bits := 305384370382707057940617534121210907442034528106233926936221602666486064769129944343374395009021974946500727821,
    width := 14,
    degs := List.replicate 14 140910575864361207660271347088187818828755545633566347802991263396227048551774161993401197877827282721139089,
    tails := List.replicate 14 140910575864361207660271347088187818828755545633566347802991263396227048551774161993401197877827282721139089,
    count := 256, tiers := 3 }

set_option Elab.async false in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem comp_prompt_bounds :
    VecNatPolLe pAns_smallJ.1.1.1.2.1 s_pAns_sim1 ∧
    VecNatPolLe pAns_smallJ.1.1.2     s_pAns_small ∧
    VecNatPolLe pAns_smallJ.1.2.2.2   s_pAns_asks ∧
    VecNatPolLe pAns_smallJ.2.1       s_pAns_events := by
  prove_vecnat_pol_conj
    [QL.Named.MinimalKEM.QL.OracularTold.withoutFirstRow.xdata]
    [comp_d1_bounds, comp_d2_bounds, comp_d3_bounds]

end QL.MLKEMn256
