import QL.MLKEMn256.SmallJ.VecNatRunner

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

abbrev smallJAnsweredData := pAns_smallJ

set_option Elab.async false in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
certify_vecnat_fields comp_degree_remaining
  [d1_smallJ.1.1.1.2.2.2, d2_smallJ.1.1.1.2.2.2, d3_smallJ.1.1.1.2.2.2]
  [] [] through 100

end QL.MLKEMn256
