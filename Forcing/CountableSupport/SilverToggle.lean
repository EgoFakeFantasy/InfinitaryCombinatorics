import SilverParity

/-! Flipping exactly one digit changes the parity of every longer prefix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Silver
open BinaryTree YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T true

variable (M : Structure.{u}) in
private set_predicate Track_d / track_m (k i F H n) in M :=
  ⟪(n ∈ k ∨ Formula.satisfies_extensionalEq_iff_eq(n,k)) →
    ((n ∈ F ↔ n ∈ H) ↔ i ∉ n)⟫

private theorem toggle {P Q X Y : Prop} :
    (((P ↔ X) ↔ (Q ↔ Y)) ↔ ((P ↔ Q) ↔ (X ↔ Y))) := by
  by_cases p : P <;> by_cases q : Q <;> by_cases x : X <;> simp [p,q,x]

include Z in
/-- The two runs agree up to the changed digit and have opposite
values thereafter. Taking i = k gives uniqueness on an unchanged word. -/
theoremₛ compare_runs (hw : M.IsOmega w) (hk : M.mem k w)
    (left : Run_d M w s F) (right : Run_d M w t H)
    (link : ∀ j, M.mem j k → ∃ x y, Entry_d M j x s ∧ Entry_d M j y t ∧
      (((∀ a, ¬ M.mem a x) ↔ (∀ a, ¬ M.mem a y)) ↔ i ≠ j)) :
    (M.mem k F ↔ M.mem k H) ↔ ¬ M.mem i k := by
  suffices ∀ n, M.mem n w → Track_d M k i F H n from this k hk (.inr rfl)
  apply hw.induction (Track_d M k i F H)
  · obtainₛ L,mem := ⟪n ∈ w | track_sat_l(k,i,F,H,n)⟫
    exact ⟨L,mem⟩
  · intro z empty _
    exact ⟨fun _ => empty i,fun _ => ⟨fun _ => right.1 z empty,fun _ => left.1 z empty⟩⟩
  intro n hn ih m sm mk
  have nk : M.mem n k := mk.elim
    (fun lt => ((hw.isOrdinal kp).mem hk).transitive m lt n sm.predecessor_mem)
    (fun eq => eq ▸ sm.predecessor_mem)
  obtain_dep ⟨x,y,nx,ny,change⟩ := link n nk
  rw [left.2 n hn m x sm nx,right.2 n hn m y sm ny,toggle,ih (.inl nk),change]
  have out : (¬ M.mem i m) ↔ ¬ M.mem i n ∧ i ≠ n := by
    constructor
    · exact fun h => ⟨fun lt => h ((sm i).mpr (.inl lt)),fun e => h (e.symm ▸ sm.predecessor_mem)⟩
    rintro ⟨h,ne⟩ im
    exact ((sm i).mp im).elim h (fun eq => ne (Z.1.eq_of_same_members i n eq))
  rw [out]
  by_cases eq : i = n
  · subst i
    simp [KP.mem_irrefl_d kp n]
  simp [eq]

theoremₛ same_run (hw : M.IsOmega w) (hk : M.mem k w)
    (seq : M.IsSetFunctionFromTo pairs t k B)
    (left : Run_d M w t F) (right : Run_d M w t H) : M.mem k F ↔ M.mem k H := by
  refine (compare_runs Z (i := k) hw hk left right ?_).mpr (KP.mem_irrefl_d kp k)
  intro j jk
  obtain_dep ⟨x,_,jx⟩ := seq.2.2 j jk
  exact ⟨x,x,jx,jx,fun _ eq => KP.mem_irrefl_d kp k (eq.symm ▸ jk),fun _ => Iff.rfl⟩

end Silver
end InfinitaryCombinatorics.CountableSupport
