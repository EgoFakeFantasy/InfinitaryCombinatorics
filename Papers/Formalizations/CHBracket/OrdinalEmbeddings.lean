import Formalizations.CHBracket.OrdinalAbsoluteness
import Formalizations.CHBracket.RelativeDiagonal

/-!
# Transport of the forcing presentation

All comparisons below refer to the ambient structure. They use
elementarity between the two small models and the preceding
absoluteness results.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}

structure Embedding (M N : TransitiveModel S) where
  map : M.X.Domain → N.X.Domain
  elem : ElementaryIn (M := M.X) (N := N.X) map

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem ordinal (x : M.X.Domain) : M.X.IsOrdinal x ↔ S.IsOrdinal x.val := by
  let ρ : Env M.X 1 := ⟨fun _ => x,fun _ => x⟩
  exact (KP.ord0_sat_l (ZFCMinus.models_kp_l M.theory) ρ .newest).symm.trans
    ((M.delta (KP.ord0_delta_l _) ρ).trans
      (KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l M.z)) _ .newest))

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)

theorem transfer {n} {φ : Formula 1 n} (h : φ.FreeClosed) (ρ : Env M.X n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l e.map ρ) φ :=
  e.elem φ h ρ _ (fun _ => rfl)

theorem mem (x y : M.X.Domain) : S.mem x.val y.val ↔ S.mem (e.map x).val (e.map y).val := by
  let ρ : Env M.X 2 := ⟨![x,y],fun _ => x⟩
  let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
  exact (Formula.satisfies_mem_iff ρ (.bound 0) (.bound 1)).symm.trans
    ((e.transfer (φ := φ) ⟨rfl,rfl⟩ ρ).trans (Formula.satisfies_mem_iff _ _ _))

theorem ordinal (x : M.X.Domain) : S.IsOrdinal x.val ↔ S.IsOrdinal (e.map x).val := by
  let ρ : Env M.X 1 := ⟨fun _ => x,fun _ => x⟩
  rw [← M.ordinal x,← N.ordinal (e.map x)]
  exact (KP.ord0_sat_l (ZFCMinus.models_kp_l M.theory) ρ .newest).symm.trans
    ((e.transfer (KP.ord0_m_freeClosed _ rfl) ρ).trans
      (KP.ord0_sat_l (ZFCMinus.models_kp_l N.theory) _ .newest))

theorem entry (a b R : M.X.Domain) :
    Rd_entry_d a.val b.val R.val ↔
      Rd_entry_d (e.map a).val (e.map b).val (e.map R).val := by
  let ρ : Env M.X 3 := ⟨![a,b,R],fun _ => a⟩
  rw [← M.entry a b R,← N.entry (e.map a) (e.map b) (e.map R)]
  exact (rd_entry0_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((e.transfer (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) ρ).trans
      (rd_entry0_sat_l N.ext _ _ _ _))

theorem laws (k B R L : M.X.Domain) :
    Laws_d (S := S) k.val B.val R.val L.val ↔
      Laws_d (S := S) (e.map k).val (e.map B).val (e.map R).val (e.map L).val := by
  let ρ : Env M.X 4 := ⟨![k,B,R,L],fun _ => k⟩
  rw [← M.laws k B R L,← N.laws (e.map k) (e.map B) (e.map R) (e.map L)]
  exact (laws_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((e.transfer (laws_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ).trans
      (laws_sat_l N.ext _ _ _ _ _))

theorem project (B R L i p a : M.X.Domain) :
    Project_d (S := S) B.val R.val L.val i.val p.val a.val ↔
      Project_d (S := S) (e.map B).val (e.map R).val (e.map L).val (e.map i).val (e.map p).val (e.map a).val := by
  let ρ : Env M.X 6 := ⟨![B,R,L,i,p,a],fun _ => B⟩
  rw [← M.project B R L i p a,← N.project (e.map B) (e.map R) (e.map L) (e.map i) (e.map p) (e.map a)]
  exact (project_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((e.transfer (project_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρ).trans
      (project_sat_l N.ext _ _ _ _ _ _ _))

theorem meet (B R p q a : M.X.Domain) :
    Meet_d (S := S) B.val R.val p.val q.val a.val ↔
      Meet_d (S := S) (e.map B).val (e.map R).val (e.map p).val (e.map q).val (e.map a).val := by
  let ρ : Env M.X 5 := ⟨![B,R,p,q,a],fun _ => B⟩
  rw [← M.meet B R p q a,← N.meet (e.map B) (e.map R) (e.map p) (e.map q) (e.map a)]
  exact (meet_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((e.transfer (meet_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ).trans
      (meet_sat_l N.ext _ _ _ _ _ _))

theorem height (w k : M.X.Domain)
    (s : OmegaClosed_d (S := S) M.U w.val) (t : OmegaClosed_d (S := S) N.U (e.map w).val) :
    Tall_d (S := S) w.val k.val ↔
      Tall_d (S := S) (e.map w).val (e.map k).val := by
  let ρ : Env M.X 2 := ⟨![w,k],fun _ => w⟩
  rw [← M.height w k s,← N.height (e.map w) (e.map k) t]
  exact (tall_sat_l M.ext ρ (.bound 0) (.bound 1)).symm.trans
    ((e.transfer (tall_m_freeClosed _ _ rfl rfl) ρ).trans
      (tall_sat_l N.ext _ _ _))

theorem support (w k B L : M.X.Domain)
    (s : OmegaClosed_d (S := S) M.U w.val) (t : OmegaClosed_d (S := S) N.U (e.map w).val) :
    Support_d (S := S) w.val k.val B.val L.val ↔
      Support_d (S := S) (e.map w).val (e.map k).val (e.map B).val (e.map L).val := by
  let ρ : Env M.X 4 := ⟨![w,k,B,L],fun _ => w⟩
  rw [← M.support w k B L s,← N.support (e.map w) (e.map k) (e.map B) (e.map L) t]
  exact (support_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((e.transfer (support_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ).trans
      (support_sat_l N.ext _ _ _ _ _))

end Embedding
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
