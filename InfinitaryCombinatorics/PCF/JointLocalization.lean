import InfinitaryCombinatorics.PCF.GeneratorLaw

/-!
# Localize several labels at one small outer law

For a finite family of representations of generator limits the *same*
small Fubini sum suffices for all the coordinates. At the induction
step run scalar localization on the small sums already constructed
over each refinement of the test tail. No bound on the number of tests
or on the set of available approximants is imposed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {A X L J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {F : Finset J} {S : L → Set X} {V : J → X → Ideal A}
  {T : J → Set A} {τ : J → Cardinal.{u}}

/-- A single choice of at most κ witnesses on an arbitrary initial tail. -/
theorem finite_joint_localization [Nonempty L]
    (hne : ∀ l, (S l).Nonempty) (hd : ∀ l m, ∃ n, S n ⊆ S l ∩ S m)
    (hk : ℵ₀ ≤ κ) (hT : ∀ j ∈ F, #(T j) ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hprog : ∀ i, #A < a i) (hB : JechSystem a B)
    (hu : ∀ j ∈ F, ∀ x, (V j x).IsUltrafilterDual)
    (hc : ∀ j ∈ F, ∀ x, (V j x).Eventually (T j))
    (he : ∀ j ∈ F, ∀ x, (V j x).Eventually (B (τ j)))
    (hl : ∀ j ∈ F, ∀ ν < τ j, ∃ l, ∀ x ∈ S l, (V j x).Small (B ν)) :
    ∀ l : L, ∃ (Y : Type u) (f : Y → X) (D : Ideal Y),
      #Y ≤ κ ∧ D.IsUltrafilterDual ∧ (∀ y, f y ∈ S l) ∧
      ∀ j ∈ F, HasTrueCofinality (frame a (D.fubini fun y => V j (f y))) (length (τ j)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro l
    obtain ⟨x,hx⟩ := hne l
    exact ⟨PUnit.{u+1},fun _ => x,Ideal.excludePoint PUnit.unit,
      mk_punit.trans_le (one_le_aleph0.trans hk),
      Ideal.excludePoint_isUltrafilterDual _,fun _ => hx,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert j F _ ih =>
    have hsub := Finset.subset_insert j F
    have hj := Finset.mem_insert_self j F
    choose Y f D hY hD hf ht using ih (fun i hi => hT i (hsub hi))
      (fun i hi => hu i (hsub hi)) (fun i hi => hc i (hsub hi))
      (fun i hi => he i (hsub hi)) (fun i hi => hl i (hsub hi))
    let W (m : L) := (D m).fubini fun y => V j (f m y)
    have hw (m : L) : (W m).IsUltrafilterDual :=
      (hD m).fubini _ (fun _ => hu j hj _)
    choose b _ hb using fun m => ultra_tcf_indexed hr (hw m)
    let R (l : L) := {m | S m ⊆ S l}
    have hrn (l) : (R l).Nonempty := ⟨l,Subset.rfl⟩
    have hrd (l m) : ∃ n, R n ⊆ R l ∩ R m := by
      obtain ⟨n,hn⟩ := hd l m
      exact ⟨n, fun r h => ⟨(show S r ⊆ S n from h).trans (hn.trans inter_subset_left),
        (show S r ⊆ S n from h).trans (hn.trans inter_subset_right)⟩⟩
    have hlt (ν) (hv : ν < τ j) : ∃ l, ∀ m ∈ R l, (W m).Small (B ν) := by
      obtain ⟨l,hl'⟩ := hl j hj ν hv
      exact ⟨l,fun m hm => (D m).eventually_of_forall fun y => hl' _ (hm (hf m y))⟩
    intro l
    have ho := smallOn_of_generator_limit R hrn hrd hk (hT j hj) hr hp hprog hB hw hb
      (fun m => (D m).eventually_of_forall fun y => hc j hj (f m y))
      (fun m => (D m).eventually_of_forall fun y => he j hj (f m y)) hlt l
    obtain ⟨M,hm,hM,E,hE,_,hfinal⟩ := ho.fubini hr hp hw hb
    let Z := Σ m : M, Y m.val
    let g (z : Z) := f z.1.val z.2
    let P (m : M) : Ideal Z := (D m.val).pushforward (fun y => ⟨m,y⟩)
    have hz : #Z ≤ κ := by
      dsimp [Z]
      rw [mk_sigma]
      exact (sum_le_sum _ (fun _ : M => κ) (fun m => hY m.val)).trans
        ((sum_const' _ _).trans_le ((mul_le_mul' hM le_rfl).trans_eq (mul_eq_self hk)))
    refine ⟨Z,g,E.fubini P,hz,hE.fubini _ (fun m => (hD m.val).pushforward _),
      fun z => hm z.1.property (hf _ _),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hfinal
    exact hB.tcf_sum_of_eventually hr hprog hE
      (V := fun m : M => (D m.val).fubini fun y => V i (f m.val y))
      (fun m => (hD m.val).fubini _ (fun _ => hu i (hsub hi) _))
      (E.eventually_of_forall fun m => ht m.val i hi)

end InfinitaryCombinatorics.PCF
