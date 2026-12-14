import PPointLevels
import YesMetaZFC.Model.Forcing.Proper.Generic.Ground

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace PPoint

open YesMetaZFC.SetTheory.Internal

/-- Reflect the diagonal witness in H(χ). All quantifiers in the
matrix are bounded, including the range variable X. -/
theorem reflect_diagonal {ω D F H T c d N S} (hw : M.IsOmega ω)
    (base : PBase_d pairs ω D) (seq : Levels M ω D F)
    (tr : M.TransitiveSet H)
    (rel : ∀ x y, Entry_d M x y T ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (sub : Ssub_d pairs c d H T N S) (elem : Selem_d pairs ω c d)
    (wn : M.mem ω N) (dn : M.mem D N) (fn : M.mem F N) :
    ∃ Y, M.mem Y N ∧ Diagonal_d M ω D F Y := by
  let L := smdl_structure_l pairs (R := T) sub.source.2.1
  let Q := smdl_structure_l pairs (R := S) sub.target.2.1
  let w : L.Domain := ⟨ω, sub.subset ω wn⟩
  let A : L.Domain := ⟨D, sub.subset D dn⟩
  let f : L.Domain := ⟨F, sub.subset F fn⟩
  let ρ : Env L 3 := ((⟨fun _ => w, fun _ => w⟩ : Env L 1).push A).push f
  let η : Env Q 3 := ((⟨fun _ => ⟨ω, wn⟩, fun _ => ⟨ω, wn⟩⟩ : Env Q 1).push ⟨D, dn⟩).push ⟨F, fn⟩
  let φ : UnarySchema 3 := { code := closedₛ diagonal_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have mem (a b : L.Domain) : L.mem a b ↔ M.mem a.val b.val :=
    smem_member_l pairs sub.source rel a b
  have edge := smem_entry_l pairs sub.source rel tr
  have law (Y : L.Domain) : φ.denote ρ Y ↔ Diagonal_d M ω D F Y.val := by
    have read : φ.denote ρ Y ↔ Diagonal_d L w A f Y :=
      readₛ diagonal_sat_l L (smem_ext_l pairs sub.source rel tr Z.1) (ρ.push Y)
        (.bound 3) (.bound 2) (.bound 1) .newest
    refine read.trans ?_
    constructor
    · rintro ⟨yd, good⟩
      refine ⟨(mem Y A).mp yd, fun i hi => ?_⟩
      let a : L.Domain := ⟨i, tr ω w.property i hi⟩
      obtain_dep ⟨n, hn, an, pick⟩ := good a ((mem a w).mpr hi)
      refine ⟨n.val, (mem n w).mp hn, (mem a n).mp an, fun X xd nx z zy zn => ?_⟩
      let x : L.Domain := ⟨X, tr D A.property X xd⟩
      let v : L.Domain := ⟨z, tr Y.val Y.property z zy⟩
      exact (mem v x).mp (pick x ((mem x A).mpr xd) ((edge n x f).mpr nx) v
        ((mem v Y).mpr zy) (fun h => zn ((mem v n).mp h)))
    rintro ⟨yd, good⟩
    refine ⟨(mem Y A).mpr yd, fun i hi => ?_⟩
    obtain_dep ⟨n, hn, an, pick⟩ := good i.val ((mem i w).mp hi)
    let a : L.Domain := ⟨n, tr ω w.property n hn⟩
    refine ⟨a, (mem a w).mpr hn, (mem i a).mpr an, fun x xd nx z zy zn => ?_⟩
    exact (mem z x).mpr (pick x.val ((mem x A).mp xd) ((edge a x f).mp nx)
      z.val ((mem z Y).mp zy) (fun h => zn ((mem z a).mpr h)))
  obtain_dep ⟨Y, diag⟩ := level_diagonal Z hw base seq
  let y : L.Domain := ⟨Y, tr D A.property Y diag.1⟩
  obtain_dep ⟨v, hv⟩ := selem_witness_l pairs zf hw sub elem φ ρ η
    (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) ⟨y, (law y).mpr diag⟩
  exact ⟨v.val, v.property, (law ⟨v.val, sub.subset v.val v.property⟩).mp hv⟩

end PPoint

end InfinitaryCombinatorics.CountableSupport
