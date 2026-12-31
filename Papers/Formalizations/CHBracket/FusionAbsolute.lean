import Formalizations.CHBracket.FusionLaws
import Formalizations.CHBracket.FusionChanges

/-!
# Absoluteness of internal fusion and of the strict support bound

All tests on a fixed sequence are bounded. The unbounded quantifiers
over graphs of sequences are handled by closure under omega sequences.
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

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem coversChanges (k w B R L p f : M.X.Domain) :
    CoversChanges_d (S := M.X) k w B R L p f ↔ CoversChanges_d (S := S) k.val w.val B.val R.val L.val p.val f.val := by
  let ρ : Env M.X 7 := ⟨![k,w,B,R,L,p,f],fun _ => k⟩
  exact (coversChanges_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((M.delta (coversChanges_delta ..) ρ).trans (coversChanges_sat_l M.z.1 _ _ _ _ _ _ _ _))

theorem stableRows (k w B R L E Y F : M.X.Domain) :
    StableRows_d (S := M.X) k w B R L E Y F ↔ StableRows_d (S := S) k.val w.val B.val R.val L.val E.val Y.val F.val := by
  let ρ : Env M.X 8 := ⟨![k,w,B,R,L,E,Y,F],fun _ => k⟩
  exact (stableRows_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((M.delta (stableRows_delta ..) ρ).trans (stableRows_sat_l M.z.1 _ _ _ _ _ _ _ _ _))

theorem fusesRows (k w B R L E Y F r : M.X.Domain) :
    Fuses_d (S := M.X) k w B R L E Y F r ↔ Fuses_d (S := S) k.val w.val B.val R.val L.val E.val Y.val F.val r.val := by
  let ρ : Env M.X 9 := ⟨![k,w,B,R,L,E,Y,F,r],fun _ => k⟩
  exact (fusesRows_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)).symm.trans
    ((M.delta (fusesRows_delta ..) ρ).trans (fusesRows_sat_l M.z.1 _ _ _ _ _ _ _ _ _ _))

theorem countedRows (k w B R L : M.X.Domain) (closed : OmegaClosed_d (S := S) M.U w.val) :
    Counted_d (S := M.X) k w B R L ↔ Counted_d (S := S) k.val w.val B.val R.val L.val := by
  constructor
  · intro h p hp
    let P : M.X.Domain := ⟨p,M.down B.property hp⟩
    obtain ⟨f,g,u⟩ := h P hp
    exact ⟨_,(M.graph _ _ _).mp g,(M.coversChanges _ _ _ _ _ P _).mp u⟩
  intro h p hp
  obtain ⟨f,g,u⟩ := h p.val hp
  let F : M.X.Domain := ⟨_,M.get_graph (w := w) (k := k) closed g⟩
  exact ⟨F,(M.graph _ _ _).mpr g,(M.coversChanges _ _ _ _ _ _ F).mpr u⟩

theorem fusionRows (k w B R L E Y : M.X.Domain) (closed : OmegaClosed_d (S := S) M.U w.val) :
    Fusion_d (S := M.X) k w B R L E Y ↔
      Fusion_d (S := S) k.val w.val B.val R.val L.val E.val Y.val := by
  constructor
  · intro h f g u
    let F : M.X.Domain := ⟨_,M.get_graph (k := B) (w := w) closed g⟩
    obtain ⟨r,m,v⟩ := h F ((M.graph _ _ F).mpr g) ((M.stableRows _ _ _ _ _ _ _ F).mpr u)
    exact ⟨_,m,(M.fusesRows _ _ _ _ _ _ _ F r).mp v⟩
  intro h f g u
  obtain ⟨r,m,v⟩ := h _ ((M.graph _ _ _).mp g) ((M.stableRows _ _ _ _ _ _ _ _).mp u)
  let A : M.X.Domain := ⟨_,M.down B.property m⟩
  exact ⟨A,m,(M.fusesRows _ _ _ _ _ _ _ _ A).mpr v⟩

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)

theorem countedRows (k w B R L : M.X.Domain)
    (s : OmegaClosed_d (S := S) M.U w.val) (t : OmegaClosed_d (S := S) N.U (e.map w).val) :
    Counted_d (S := S) k.val w.val B.val R.val L.val ↔
      Counted_d (S := S) (e.map k).val (e.map w).val (e.map B).val (e.map R).val (e.map L).val := by
  let ρ : Env M.X 5 := ⟨![k,w,B,R,L],fun _ => k⟩
  rw [← M.countedRows k w B R L s,← N.countedRows (e.map k) (e.map w) (e.map B) (e.map R) (e.map L) t]
  exact (countedRows_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((e.transfer (countedRows_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ).trans
      (countedRows_sat_l N.ext _ _ _ _ _ _))

theorem fusionRows (k w B R L E Y : M.X.Domain)
    (s : OmegaClosed_d (S := S) M.U w.val) (t : OmegaClosed_d (S := S) N.U (e.map w).val) :
    Fusion_d (S := S) k.val w.val B.val R.val L.val E.val Y.val ↔
      Fusion_d (S := S) (e.map k).val (e.map w).val (e.map B).val (e.map R).val (e.map L).val (e.map E).val (e.map Y).val := by
  let ρ : Env M.X 7 := ⟨![k,w,B,R,L,E,Y],fun _ => k⟩
  rw [← M.fusionRows k w B R L E Y s,← N.fusionRows (e.map k) (e.map w) (e.map B) (e.map R) (e.map L) (e.map E) (e.map Y) t]
  exact (fusionRows_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((e.transfer (fusionRows_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl) ρ).trans
      (fusionRows_sat_l N.ext _ _ _ _ _ _ _ _))

end Embedding
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
