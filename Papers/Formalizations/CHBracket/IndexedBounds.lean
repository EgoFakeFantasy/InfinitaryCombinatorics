import Formalizations.CHBracket.InternalRectangles

/-!
# Bounding the indices of a small family

The codes for an externally small family need not have been chosen
in the inner model. Regularity bounds them by a single ordinal.
Separation in the inner model then gives a small internal cover.

Haoxuan Ye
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
variable {V X Y F G A B C D E W P R T U H N K L J b i j k x y z a α β γ p q r s t u v : S.Domain}


namespace Indexed
variable {M : TransitiveModel S} (h : M.Indexed κ X F)

include h in
theorem inverse (s : S.MemberSubset Y X) :
    ∃ J, S.IsSetInjectionFromTo (pairing M.z) J Y κ ∧
      ∀ y i, Rd_entry_d y i J → Rd_entry_d i y F := by
  let ρ := (Definable.nilEnv F).push F
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2) }
  have read y i : φ.denote ρ y i ↔ Rd_entry_d i y F :=
    readₛ rd_entry0_sat_l M.z.1 ((ρ.push y).push i) .newest (.bound 1) (.bound 2)
  obtain ⟨J,f,u⟩ := ZFC.uniformize_formula_l (pairing M.z) M.z φ ρ (X := Y) (Y := κ) (by
    intro y a
    obtain ⟨i,b,k⟩ := h.total _ (s _ a)
    exact ⟨i,b,(read _ _).mpr k⟩)
  have r : ∀ y i, Rd_entry_d y i J → Rd_entry_d i y F := fun _ _ m =>
    (read _ _).mp (u _ _ m)
  exact ⟨J,⟨f,fun x y i a b => h.unique _ (f.output_mem_of_pairMember a) _ _ (r _ _ a) (r _ _ b)⟩,r⟩

include h in
theorem restrict (a : S.mem α M.U) (l : S.MemberSubset α κ) :
    ∃ W, S.MemberSubset W X ∧ M.Indexed α W F ∧
      ∀ x, S.mem x X → ∀ i, S.mem i α → Rd_entry_d i x F → S.mem x W := by
  let A : M.X.Domain := ⟨α,a⟩
  let Y : M.X.Domain := ⟨X,h.set⟩
  let r : M.X.Domain := ⟨F,h.codes⟩
  have ext := M.ext
  have sep : Sep_schema_d M.X := M.separation
  obtainₛ W,w := ⟪x ∈ Y | ∃ i ∈ A, rd_entry0_sat_l(i,x,r)⟫ via sep
  refine ⟨W.val,fun _ m => ((w ⟨_,M.down W.property m⟩).mp m).1,
    ⟨W.property,h.codes,fun i b => h.unique i (l i b),?_⟩,?_⟩
  · intro x b
    obtain ⟨_,i,t,v⟩ := (w ⟨x,M.down W.property b⟩).mp b
    exact ⟨i.val,t,(M.entry _ _ _).mp v⟩
  intro x u i j v
  exact (w ⟨x,M.down h.set u⟩).mpr ⟨u,⟨i,M.down a j⟩,j,(M.entry _ _ _).mpr v⟩

include h in
theorem cover (reg : S.IsRegularCardinal (pairing M.z) κ)
    (down : S.MemberSubset κ M.U) (s : S.MemberSubset Y X)
    (m : SmallSet_d (pairing M.z) κ Y) :
    ∃ α W, S.mem α κ ∧ S.MemberSubset Y W ∧ S.MemberSubset W X ∧
      SmallSet_d (pairing M.z) κ W ∧ M.Indexed α W F := by
  obtain ⟨J,f,u⟩ := h.inverse s
  have z := ZFC.models_zf_l M.z
  obtain ⟨T,t⟩ := ZF.exists_range_of_setFunction z (pairing M.z) f.1.1 f.1.2.1
  have sub : S.MemberSubset T κ :=
    fun i j => f.1.output_mem_of_pairMember ((t i).mp j).choose_spec
  have b : S.IsSetFunctionFromTo (pairing M.z) J Y T :=
    ⟨f.1.1,f.1.2.1,fun x l => by
      obtain ⟨i,_,e⟩ := f.1.2.2 x l
      exact ⟨i,(t i).mpr ⟨_,e⟩,e⟩⟩
  obtain ⟨μ,lt,sz⟩ := m
  have size := ZF.ordinal_image_bound_l (pairing M.z) z (reg.1.1.mem lt) sz b (by
    intro i k
    obtain ⟨x,j⟩ := (t i).mp k
    exact ⟨x,f.1.input_mem_of_pairMember j,j⟩)
  obtain ⟨α,a,l⟩ := regular_cut M.z reg lt sub size
  obtain ⟨W,d,i,r⟩ := h.restrict (down _ a) (reg.1.1.transitive.memberSubset a)
  obtain ⟨g,k,_⟩ := i.inverse (fun _ => id)
  refine ⟨α,W,a,?_,d,⟨α,a,g,k⟩,i⟩
  intro x m
  obtain ⟨y,v,e⟩ := b.2.2 x m
  exact r _ (s _ m) _ (l _ v) (u _ _ e)

end Indexed

end TransitiveModel
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
