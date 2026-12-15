import InfinitaryCombinatorics.PCF.StrictHeightRefinement

/-!
# A single strict graph carrying the original limit label

The admissibility predicates may vary by site. The resulting graph
lies in the original menu at every natural rank, not only on the
support used to witness its cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {U : Ideal I} {T : Set I} {τ : Cardinal.{u}}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {d : I → ℕ} {H : ℕ → Set ℕ} {r : I → ℕ → A} {R : I → ℕ → Prop}

theorem strict_graph_limit (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #A < a i) (hB : JechSystem a B)
    (hk : #T = ℵ₀) (hp' : ∀ i, #T < a i) (ht : U.Eventually T)
    (hm : ∀ S : Set I, U.Eventually S → #T ≤ #S)
    (hi : Set.InjOn d T) (hc : ∀ i, IsCofinal (H i))
    (hh : U.Eventually fun i => IsCofinal {n ∈ H (d i) | R i n ∧ r i n ∈ B τ})
    (hl : ∀ ν < τ, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, r i n ∉ B ν) :
    ∃ (g : ℕ → ℕ) (S : Set I), StrictMono g ∧ (∀ i, g i ∈ H i) ∧
      S ⊆ T ∧ (∀ i ∈ S, R i (g (d i))) ∧ OnSupport a ((fun i => r i (g (d i))) '' S) τ := by
  classical
  obtain ⟨b,hp₀⟩ := strict_height_refinement d H hc
  let J (i) := {n ∈ H (d i) | b (d i) ≤ n ∧ R i n}
  have ha : U.Eventually fun i => IsCofinal {n ∈ J i | r i n ∈ B τ} := by
    apply U.eventually_mono hh
    intro i he t
    obtain ⟨n,⟨hn,ho,hv⟩,hm⟩ := he (max t (b (d i)))
    exact ⟨n,⟨⟨hn,(le_max_right _ _).trans hm,ho⟩,hv⟩,(le_max_left _ _).trans hm⟩
  have hlow (ν) (hv : ν < τ) : U.Eventually fun i =>
      ∃ m : ℕ, ∀ n ≥ m, n ∈ J i → r i n ∉ B ν := by
    apply U.eventually_mono (hl ν hv)
    rintro i ⟨m,h⟩
    exact ⟨m,fun n hn _ => h n hn⟩
  obtain ⟨X,F,w,c,hx,hF,hw,htc,_,D,hD,hd⟩ :=
    stable_traces_of_generator_limit hr hp hB hk.ge hp' ht hm ha hlow
  have hne : (univ : Set X).Nonempty := by
    by_contra hn
    exact hD.1.not_eventually_false (D.eventually_of_forall (fun x => hn ⟨x,trivial⟩))
  letI : Nonempty X := ⟨hne.choose⟩
  obtain ⟨g,hg,hmem,hbig⟩ := hp₀ X F w (hx.trans_eq hk)
    (fun x => hk.ge.trans (htc x).1) (fun x => hi.mono (hF x))
    (fun x i h => ⟨(hw x i h).1.1,(hw x i h).1.2.1⟩)
  let S := {i | ∃ x, i ∈ F x ∧ g (d i) = w x i}
  let Y := (fun i => r i (g (d i))) '' S
  have ho (x) : OnSupport a Y (c x) := by
    apply ((htc x).2 _ (fun _ h => h.1) (hk.le.trans (hbig x))).mono
    rintro _ ⟨i,h,rfl⟩
    exact ⟨i,⟨x,h⟩,congrArg (r i) h.2⟩
  choose V hv he hs using ho
  refine ⟨g,S,hg,hmem,?_,?_,_,hD.fubini V hv,?_,
    fubini_tcf hr (fun i => hx.trans_lt (hp' i)) V hv hs hD hd⟩
  · rintro i ⟨x,h,_⟩
    exact hF x h
  · rintro i ⟨x,h,e⟩
    rw [e]
    exact (hw x i h).1.2.2
  intro h
  exact hD.1.not_eventually_false (D.eventually_mono h (fun x hh => he x hh))

end InfinitaryCombinatorics.PCF
