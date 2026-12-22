import Formalizations.UniversalNull.DigitProfiles
import Formalizations.UniversalNull.TransposeProfiles

/-! The sum of the threshold indicators recovers the original digit, also at mesh zero. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {hw : M.IsOmega w} {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
open YesMetaZFC.SetTheory.Internal
variable (pf : Profile_d pairs w J f) (n : Mesh Z hw)
variable (zero : ∀ m : Mesh Z hw, ent m.val (0 : Mesh Z hw).val a)
    (one : ∀ m : Mesh Z hw, ent m.val m.val b)
    (lines : ∀ i g, ent i g G → DigitLine_d M J f n.val i a b g)
    (p : Profiles_d pairs w n.val J G)
    (q' : Profiles_d pairs w J n.val R)
    (flip' : Transposed_d M n.val J G R)

include zero one in
theoremₛ endpoint_digit (pr : Profile_d pairs w J g) (hj : M.mem j J)
    (m : Mesh Z hw) (decision : (Exceeds_d M f n.val j i ∧ ent j b g) ∨
      (¬ Exceeds_d M f n.val j i ∧ ent j a g)) :
    (Exceeds_d M f n.val j i → term Z pr m hj = m) ∧
    (¬ Exceeds_d M f n.val j i → term Z pr m hj = 0) := by
  rcases decision with ⟨yes,jb⟩ | ⟨no,ja⟩
  · have eq : b = atVoter Z pr hj := (pr j hj).choose_spec.2.2 b jb
    exact ⟨fun _ => Mesh.ext (digit_at (voter_real Z pr hj) (n := m) (eq ▸ one m)),
      fun h => (h yes).elim⟩
  have eq : a = atVoter Z pr hj := (pr j hj).choose_spec.2.2 a ja
  exact ⟨fun h => (no h).elim,fun _ =>
    Mesh.ext (digit_at (voter_real Z pr hj) (n := m) (eq ▸ zero m))⟩

include zero one lines p flip' in
theoremₛ count_thresholds (hj : M.mem j J) :
    total Z (row_profile Z q' hj) n (fun _ h => h) n.small = term Z pf n hj * n := by
  have pr := row_profile Z q' hj
  have at_i (i : M.Domain) (hi : M.mem i n.val) :
      (M.mem i (term Z pf n hj).val → term Z pr n hi = n) ∧
      (¬ M.mem i (term Z pf n hj).val → term Z pr n hi = 0) := by
    have test := lines _ _ (row_entry Z p hi)
    have step (r : M.Domain) := flip' _ hi _ hj _ _ r (row_entry Z p hi) (row_entry Z q' hj)
    by_cases h : Exceeds_d M f n.val j i
    · have ib := (step b).mp ((test _ _).mpr ⟨hj,.inl ⟨h,rfl⟩⟩)
      have eq : b = atVoter Z pr hi := (pr _ hi).choose_spec.2.2 _ ib
      exact ⟨fun _ => Mesh.ext (digit_at (voter_real Z pr hi) (n := n) (eq ▸ one n)),
        fun no => (no ((exceeds_iff Z pf n hj).mp h)).elim⟩
    have ia := (step a).mp ((test _ _).mpr ⟨hj,.inr ⟨h,rfl⟩⟩)
    have eq : a = atVoter Z pr hi := (pr _ hi).choose_spec.2.2 _ ia
    exact ⟨fun yes => (h ((exceeds_iff Z pf n hj).mpr yes)).elim,fun _ =>
      Mesh.ext (digit_at (voter_real Z pr hi) (n := n) (eq ▸ zero n))⟩
  obtain_dep ⟨Y,strip,sz⟩ := total_spec Z pr n (fun _ h => h) n.small
  apply Eq.symm
  refine mul_eq ⟨_,_,Y,(term Z pf n hj).self,n.self,?_,sz⟩
  intro u
  rw [strip_read Z pr n (fun _ h => h) strip u]
  constructor
  · rintro ⟨i,hi,t,ht,key⟩
    by_cases yes : M.mem i (term Z pf n hj).val
    · exact ⟨i,yes,t,(at_i i hi).1 yes ▸ ht,key⟩
    exact (Mesh.empty t ((at_i i hi).2 yes ▸ ht)).elim
  rintro ⟨i,yes,t,ht,key⟩
  have hi := part_le (term_le Z pf n hj) i yes
  exact ⟨i,hi,t,((at_i i hi).1 yes).symm ▸ ht,key⟩

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
