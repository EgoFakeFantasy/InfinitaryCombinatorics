import InfinitaryCombinatorics.PCF.FullGraphRefinement
import InfinitaryCombinatorics.PCF.GraphLocalization

/-!
# Stable traces of the same cardinal size

Minimizing max pcf on all full-size subtraces makes one possible
cofinality persist under every full-size thinning. After the graph
refinement lemma, the resulting labels can therefore be represented
on one graph.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A X : Type u} {κ τ : Cardinal.{u}} {a : A → Cardinal.{u}}
  {d : I → A} {r : I → ℕ → A} {b : X → Cardinal.{u}}

/-- Stability under thinnings of the site set, not of its image.
The map may identify many sites. -/
def FullStableTrace (a : A → Cardinal.{u}) (d : I → A) (κ : Cardinal.{u})
    (T : Set I) (ν : Cardinal.{u}) : Prop :=
  κ ≤ #T ∧ ∀ S ⊆ T, κ ≤ #S → OnSupport a (d '' S) ν

theorem full_stable_trace (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (d : I → A) (hκ : 0 < κ) {T : Set I} (ht : κ ≤ #T) :
    ∃ S ⊆ T, ∃ ν, FullStableTrace a d κ S ν := by
  let P := {ν | ∃ S ⊆ T, κ ≤ #S ∧ OnSupport a (d '' S) ν ∧
    ∀ ρ, OnSupport a (d '' S) ρ → ρ ≤ ν}
  have ex (S : Set I) (hs : κ ≤ #S) :
      ∃ ν, OnSupport a (d '' S) ν ∧ ∀ ρ, OnSupport a (d '' S) ρ → ρ ≤ ν := by
    have hne : S.Nonempty := Set.nonempty_coe_sort.mp (mk_ne_zero_iff.mp (hκ.trans_le hs).ne')
    obtain ⟨ν,hν,hb,_⟩ := support_maximum hr hp (hne.image d)
    exact ⟨ν,hν,hb⟩
  obtain ⟨ν,hν,hb⟩ := ex T ht
  obtain ⟨ρ,⟨S,hS,hs,_,hmax⟩,hmin⟩ :=
    Cardinal.lt_wf.has_min P ⟨ν,T,Subset.rfl,ht,hν,hb⟩
  refine ⟨S,hS,ρ,hs,fun R hR hsize => ?_⟩
  obtain ⟨μ,hμ,hu⟩ := ex R hsize
  have he : μ = ρ := le_antisymm (hmax _ (hμ.mono (image_mono hR)))
    (le_of_not_gt (hmin _ ⟨R,hR.trans hS,hsize,hμ,hu⟩))
  exact he ▸ hμ

/-- Countably many sites are not required. The number of traces can
equal the size of each reservoir. The resulting graph need not use
the original ultrafilter. -/
theorem paste_graph_spectrum {T : Set I} {F : X → Set I} {w : X → I → ℕ}
    (hr : ∀ i, (a i).IsRegular) (hk : ℵ₀ ≤ κ) (hp : ∀ i, κ < a i)
    (hx : #X ≤ κ) (ht : ∀ x, F x ⊆ T)
    (hd : ∀ x, FullStableTrace a (fun i => r i (w x i)) κ (F x) (b x))
    (hl : Possible b τ) :
    ∃ (g : I → ℕ) (S : Set I), S ⊆ T ∧ (∀ i ∈ S, ∃ x, i ∈ F x ∧ g i = w x i) ∧
      OnSupport a ((fun i => r i (g i)) '' S) τ := by
  classical
  obtain ⟨hτ,D,hD,hb⟩ := hl
  have hne : (univ : Set X).Nonempty := by
    by_contra hn
    exact hD.1.not_eventually_false (D.eventually_of_forall (fun x => hn ⟨x,trivial⟩))
  letI : Nonempty X := ⟨hne.choose⟩
  obtain ⟨g,hg⟩ := full_graph_refinement hk hx F (fun x => (hd x).1) w
  let S := {i | ∃ x, i ∈ F x ∧ g i = w x i}
  let Y := (fun i => r i (g i)) '' S
  have ho (x) : OnSupport a Y (b x) := by
    apply ((hd x).2 _ (fun _ hi => hi.1) (hg x)).mono
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,⟨x,hi⟩,congrArg (r i) hi.2⟩
  choose V hv he hs using ho
  refine ⟨g,S,?_,fun _ hi => hi,_,hD.fubini V hv,?_,
    fubini_tcf hr (fun i => hx.trans_lt (hp i)) V hv hs hD hb⟩
  · rintro i ⟨x,hx,_⟩
    exact ht x hx
  intro h
  exact hD.1.not_eventually_false (D.eventually_mono h (fun x hh => he x hh))

end InfinitaryCombinatorics.PCF
