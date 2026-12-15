import InfinitaryCombinatorics.PCF.JointGraphTraces

/-!
# One height graph realizes a joint pcf type

Fix an ultrafilter on pairs and any family of at most κ observables
with values in a progressive array. Here κ is the least size of a
positive set of sites, and is infinite. All the true cofinalities
can be realized on one graph, inside any one prescribed large set of
pairs, while preserving up to κ further large sets separately. This is not an equality of the old and new ultrafilters.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I J A : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {T : Set I} {W : Ideal (I × ℕ)} {R : Set (I × ℕ)}
  {τ : J → Cardinal.{u}} {d : J → I × ℕ → A}
  {P : (I → ℕ) → Prop} {Z : J → Set (I × ℕ)}

private theorem finset_outer_law (J : Type u) :
    ∃ D : Ideal (Finset J), D.IsUltrafilterDual ∧
      ∀ j : J, D.Eventually fun F => j ∈ F := by
  classical
  let L : Ideal (Finset J) := {
    Small := fun S => ∃ G : Finset J, ∀ F, G ⊆ F → ¬ S F
    empty_small := ⟨∅,fun _ _ h => h⟩
    subset_small := by
      rintro A B ⟨G,hG⟩ h
      exact ⟨G,fun F hF hB => hG F hF (h _ hB)⟩
    union_small := by
      rintro A B ⟨G,hG⟩ ⟨H,hH⟩
      exact ⟨G ∪ H,fun F hf => not_or_intro (hG F (Finset.union_subset_iff.mp hf).1)
        (hH F (Finset.union_subset_iff.mp hf).2)⟩ }
  have hl : L.IsProper := by
    rintro ⟨G,hG⟩
    exact hG G (fun _ h => h) trivial
  obtain ⟨D,hd,h⟩ := exists_ultrafilterDual_ideal_extending L hl
  exact ⟨D,hd,fun j => h _ ⟨{j},fun _ he hn => hn (he (Finset.mem_singleton_self j))⟩⟩

/-- Use any admissible method of matching at most κ prescriptions on
κ sites apiece. No regularity of κ or separation of the observables. -/
theorem graph_law_of_refinement (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (hB : JechSystem a B) (hk : ℵ₀ ≤ #T) (ht : ∀ i, #T < a i)
    (hw : W.IsUltrafilterDual) (he : W.Eventually fun z => z.1 ∈ T)
    (hm : ∀ S : Set I, (W.pushforward Prod.fst).Eventually S → #T ≤ #S)
    (hR : W.Eventually R) (hj : #J ≤ #T) (hz : ∀ j, W.Eventually (Z j))
    (hc : ∀ j, HasTrueCofinality (frame a (W.pushforward (d j))) (length (τ j)))
    (hf : ∀ (X : Type u) [Nonempty X] (Q : X → Set I) (w : X → I → ℕ),
      #X ≤ #T → (∀ x, #T ≤ #(Q x)) → (∀ x, ∀ i ∈ Q x, (i,w x i) ∈ R) →
      ∃ g, P g ∧ ∀ x, #T ≤ #{i ∈ Q x | g i = w x i}) :
    ∃ (g : I → ℕ) (U : Ideal I), P g ∧ U.IsUltrafilterDual ∧
      U.Eventually (fun i => (i,g i) ∈ R) ∧
      (∀ S : Set I, U.Eventually S → #T ≤ #S) ∧
      (∀ j, U.Eventually fun i => (i,g i) ∈ Z j) ∧
      ∀ j, HasTrueCofinality (frame a (U.pushforward fun i => d j (i,g i))) (length (τ j)) := by
  classical
  let M (F : Finset J) := {z ∈ R | ∀ j ∈ F, z ∈ Z j}
  have hM (F) : W.Eventually (M F) := by
    induction F using Finset.induction_on with
    | empty => exact W.eventually_mono hR fun _ h => ⟨h,by simp⟩
    | @insert j F _ ih =>
      apply W.eventually_mono (W.eventually_and (hz j) ih)
      rintro _ ⟨h,h₁,h₂⟩
      refine ⟨h₁,fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact h
      exact h₂ _ hi
  choose Y Q w D b hY hD hQ hwQ hb using fun F : Finset J =>
    joint_graph_traces hr hp hB hk ht hw he hm (hM F) F (fun j _ => hc j)
  let X := Σ F : Finset J, Y F
  have hx : #X ≤ #T := by
    have hj' : #(Finset J) ≤ #T := by
      rcases finite_or_infinite J with h|h
      · letI := Fintype.ofFinite J
        exact (lt_aleph0_of_finite _).le.trans hk
      exact (mk_finset_of_infinite J).trans_le hj
    dsimp [X]
    rw [mk_sigma]
    exact (sum_le_sum _ (fun _ : Finset J => #T) hY).trans
      ((sum_const' _ _).trans_le ((mul_le_mul' hj' le_rfl).trans_eq (mul_eq_self hk)))
  haveI : Nonempty X := by
    by_contra hn
    exact (hD ∅).1.not_eventually_false ((D ∅).eventually_of_forall
      (fun y => hn ⟨⟨∅,y⟩⟩))
  obtain ⟨g,hg,hmatch⟩ := hf X (fun x => Q x.1 x.2) (fun x => w x.1 x.2)
    hx (fun x => hQ x.1 x.2) (fun x i hi => (hwQ x.1 x.2 i hi).1)
  choose V hv hvQ hsize using fun F y => full_size_ultra hk (hmatch ⟨F,y⟩)
  let W' (F) := (D F).fubini (V F)
  have hu (F) : (W' F).IsUltrafilterDual := (hD F).fubini _ (hv F)
  obtain ⟨E,hE,hl⟩ := finset_outer_law J
  refine ⟨g,E.fubini W',hg,hE.fubini _ hu,?_,?_,?_,?_⟩
  · apply E.eventually_of_forall
    intro F
    apply (D F).eventually_of_forall
    intro y
    exact (V F y).eventually_mono (hvQ F y) fun i hi =>
      (show (i,g i) ∈ R from hi.2.symm ▸ (hwQ F y i hi.1).1)
  · intro S hs
    by_contra h
    exact hE.1.not_eventually_false (E.eventually_mono hs fun F hF =>
      (hD F).1.not_eventually_false ((D F).eventually_mono hF fun y h' => h (hsize F y S h')))
  · intro j
    apply E.eventually_mono (hl j)
    intro F hjF
    apply (D F).eventually_of_forall
    intro y
    exact (V F y).eventually_mono (hvQ F y) fun i hi =>
      (show (i,g i) ∈ Z j from hi.2.symm ▸ (hwQ F y i hi.1).2 _ hjF)
  intro j
  let q (i : I) := d j (i,g i)
  apply hB.tcf_sum_of_eventually hr hp hE (V := fun F => (W' F).pushforward q)
    (fun F => (hu F).pushforward _)
  apply E.eventually_mono (hl j)
  intro F hjF
  apply fubini_tcf hr (fun i => (hY F).trans_lt (ht i))
    (fun y => (V F y).pushforward q) (fun y => (hv F y).pushforward _)
    _ (hD F) (hb F j hjF).2
  intro y
  apply FullStableTrace.read_uniform _ hr hp hB (hv F y) (hvQ F y) (hsize F y)
  refine ⟨hmatch ⟨F,y⟩,fun S hs hS => ?_⟩
  have hq : (fun i => d j (i,w F y i)) '' S ⊆ q '' S := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,hi,congrArg (fun n => d j (i,n)) (hs hi).2⟩
  exact (((hb F j hjF).1 y).2 S (fun _ hi => (hs hi).1) hS).mono hq

/-- Realize all prescribed labels by a single-valued height graph. -/
theorem simultaneous_graph_law (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (hB : JechSystem a B) (hk : ℵ₀ ≤ #T) (ht : ∀ i, #T < a i)
    (hw : W.IsUltrafilterDual) (he : W.Eventually fun z => z.1 ∈ T)
    (hm : ∀ S : Set I, (W.pushforward Prod.fst).Eventually S → #T ≤ #S)
    (hR : W.Eventually R) (hj : #J ≤ #T) (hz : ∀ j, W.Eventually (Z j))
    (hc : ∀ j, HasTrueCofinality (frame a (W.pushforward (d j))) (length (τ j))) :
    ∃ (g : I → ℕ) (U : Ideal I), U.IsUltrafilterDual ∧
      U.Eventually (fun i => (i,g i) ∈ R) ∧
      (∀ S : Set I, U.Eventually S → #T ≤ #S) ∧
      (∀ j, U.Eventually fun i => (i,g i) ∈ Z j) ∧
      ∀ j, HasTrueCofinality (frame a (U.pushforward fun i => d j (i,g i))) (length (τ j)) := by
  obtain ⟨g,U,_,hu⟩ := graph_law_of_refinement (P := fun _ => True)
    hr hp hB hk ht hw he hm hR hj hz hc (by
      intro X inst Q w hx hQ _
      obtain ⟨g,hg⟩ := full_graph_refinement hk hx Q hQ w
      exact ⟨g,trivial,hg⟩)
  exact ⟨g,U,hu⟩

end InfinitaryCombinatorics.PCF
