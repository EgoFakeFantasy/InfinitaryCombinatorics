import InfinitaryCombinatorics.PCF.StationaryGraphSums

/-!
# Localize a full width of generator limits with one outer law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X L J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {S : L → Set X} {V : J → X → Ideal A}
  {T : J → Set A} {τ : J → Cardinal.{u}}
/-- A common family and law for all the coordinates, not a separate
compression chosen once a coordinate has been fixed. -/
theorem sized_joint_localization [Nonempty L]
    (hne : ∀ l, (S l).Nonempty) (hd : ∀ l m, ∃ n, S n ⊆ S l ∩ S m)
    (hk : ℵ₀ ≤ κ) (hj : #J ≤ κ) (hT : ∀ j, #(T j) ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hprog : ∀ i, #A < a i) (hB : JechSystem a B)
    (hu : ∀ j x, (V j x).IsUltrafilterDual)
    (hc : ∀ j x, (V j x).Eventually (T j))
    (he : ∀ j x, (V j x).Eventually (B (τ j)))
    (hl : ∀ j, ∀ ν < τ j, ∃ l, ∀ x ∈ S l, (V j x).Small (B ν)) (l : L) :
    ∃ (Y : Type u) (f : Y → X) (D : Ideal Y),
      #Y ≤ κ ∧ D.IsUltrafilterDual ∧ (∀ y, f y ∈ S l) ∧
      ∀ j, HasTrueCofinality (frame a (D.fubini fun y => V j (f y))) (length (τ j)) := by
  classical
  choose Y f D hY hD hf ht using fun F : Finset J =>
    finite_joint_localization (F := F) (V := V) (τ := τ) (T := T)
      hne hd hk (fun j _ => hT j) hr hp hprog hB
      (fun j _ => hu j) (fun j _ => hc j) (fun j _ => he j) (fun j _ => hl j) l
  let I := SetIdeal.ofFilter (Filter.atTop : Filter (Finset J))
  have hi : I.IsProper := by
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  obtain ⟨E,hE,hIe⟩ := exists_ultrafilterDual_ideal_extending I hi
  have hm (j : J) : E.Eventually fun F => j ∈ F := by
    apply hIe
    change {F : Finset J | j ∈ F} ∈ SetIdeal.dual I
    rw [show SetIdeal.dual I = Filter.atTop from SetIdeal.dual_ofFilter _,Filter.mem_atTop_sets]
    exact ⟨{j},fun _ h => h (Finset.mem_singleton_self j)⟩
  let Z := Σ F : Finset J, Y F
  let g (z : Z) := f z.1 z.2
  let W (F : Finset J) : Ideal Z := (D F).pushforward (fun y => ⟨F,y⟩)
  have hZ : #Z ≤ κ := by
    have hJ : #(Finset J) ≤ κ := by
      rcases finite_or_infinite J with h|h
      · letI := Fintype.ofFinite J
        exact (lt_aleph0_of_finite _).le.trans hk
      exact (mk_finset_of_infinite J).trans_le hj
    dsimp [Z]
    rw [mk_sigma]
    exact (sum_le_sum _ (fun _ : Finset J => κ) hY).trans
      ((sum_const' _ _).trans_le ((mul_le_mul' hJ le_rfl).trans_eq (mul_eq_self hk)))
  refine ⟨Z,g,E.fubini W,hZ,hE.fubini _ (fun F => (hD F).pushforward _),
    fun z => hf z.1 z.2,?_⟩
  intro j
  exact hB.tcf_sum_of_eventually hr hprog hE
    (V := fun F => (D F).fubini fun y => V j (f F y))
    (fun F => (hD F).fubini _ (fun _ => hu j _))
    (E.eventually_mono (hm j) fun F hjF => ht F j hjF)

end InfinitaryCombinatorics.PCF
