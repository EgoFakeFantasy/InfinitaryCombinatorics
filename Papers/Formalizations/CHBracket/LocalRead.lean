import Formalizations.CHBracket.PairDecisions
import Formalizations.CHBracket.Representatives

/-!
# From separated face decisions to locally constant product colours

The support of the address consists of precisely the countably many
coordinates protected during the product fusion. No separativity of
the concrete presentation is assumed.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable {C : Type} [OrderBot Λ]

namespace Plan

omit [OrderBot Λ] in
theorem fit_refine {p q : Full D} {S : Finset Λ} {n : ℕ} {w : Λ → Word n}
    (l : q ≤ p) (fits : ∀ x, Fits S w (pull l x)) (t : Full D) (le : t ≤ q) :
    ∃ r ≤ t, r ≤ p.part S w := by
  obtain ⟨r,rt,u,h⟩ := predense (le.trans l) S n
  have match_all := fits_of_part h default
  rw [pull_comp (rt.trans le) l] at match_all
  have e : ∀ i ∈ S, u i = w i :=
    fun i hi => (match_all i hi).symm.trans (fits _ i hi)
  exact ⟨r,rt,h.trans (part_congr e).le⟩

end Plan

namespace Coordinates
open Plan

variable (K : Coordinates Λ) {p : Full D}

def choice (S : Finset Λ) (n : ℕ) (x : Z) : Assignment S n :=
  fun i => clip n (K.put default x i.val)

theorem radius (p : Full D) {S : Finset Λ} (sub : ↑S ⊆ K.support) (n : ℕ) (x : Z) :
    ∃ m, ∀ q : Cone p, (K.chart p).inside q x m → ∀ t ≤ q.val,
      ∃ r ≤ t, r ≤ Plan.face S (K.choice S n x) p := by
  let w (i : Λ) := clip n (K.put default x i)
  have ok : Fits S w (K.put default x) := fun _ _ => rfl
  have cont : Continuous (fun z => K.put default z) := K.put_cont continuous_const continuous_id
  have nb : {z | Fits S w (K.put default z)} ∈ 𝓝 x :=
    (cont.tendsto x).eventually ok.near
  obtain ⟨m,hm⟩ := Close.inside nb
  refine ⟨m,fun q h => fit_refine q.property ?_⟩
  intro a i hi
  have test := hm (K.addr p q a) (h _ (mem_range_self a)) i hi
  unfold addr at test
  rw [K.put_view _ _ (sub hi)] at test
  simpa only [full,dite_eq_left hi,choice,w] using test

theorem rectangle [Finite C] {B : ProductPartition (Full D) C} {S : Finset Λ}
    (sub : ↑S ⊆ K.support) (x y : Z) (n : ℕ) {e : C}
    (l : cone (Plan.face S (K.choice S n x) p,Plan.face S (K.choice S n y) p) ≤ B.val e) :
    ∃ m, (B.restrict (window p)).Rectangle (K.chart p) x y e m := by
  obtain ⟨u,hu⟩ := K.radius p sub n x
  obtain ⟨v,hv⟩ := K.radius p sub n y
  refine ⟨max u v,fun a b e₁ e₂ => ((window p).square.res_iff _ _).mpr ?_⟩
  apply cone_le_of_dense
  intro w le
  obtain ⟨r,hr,lr⟩ := hu a (fun _ h => (e₁ _ h).shorten (le_max_left _ _)) w.1 le.1
  obtain ⟨s,hs,ls⟩ := hv b (fun _ h => (e₂ _ h).shorten (le_max_right _ _)) w.2 le.2
  exact ⟨(r,s),⟨hr,hs⟩,le_trans (cone_mono (show (r,s) ≤
    (Plan.face S (K.choice S n x) p,Plan.face S (K.choice S n y) p) from ⟨lr,ls⟩)) l⟩

end Coordinates

namespace Decisions
variable {B : ProductPartition (Full D) C} (d : Decisions B)

def recorded : Set Λ := ⋃ n, (↑(d.guard n) : Set Λ)

def coords : Coordinates Λ :=
  Coordinates.make (d.recorded \ {⊥})
    ((countable_iUnion fun n => (d.guard n).countable_toSet).mono sdiff_subset)
    (by
      obtain ⟨i,ne,h⟩ := d.second
      exact ⟨i,mem_iUnion.mpr ⟨0,h⟩,mt mem_singleton_iff.mp ne⟩)
    (fun e => e.2 (mem_singleton _))

theorem included (n : ℕ) : ↑(d.guard n) ⊆ d.coords.support := by
  intro i hi
  by_cases e : i = ⊥
  · exact Or.inl e
  exact Or.inr ⟨mem_iUnion.mpr ⟨n,hi⟩,mt mem_singleton_iff.mp e⟩

theorem around [Finite C] (x y : Z) (ne : x.1 ≠ y.1) :
    ∃ e m, (B.restrict (window d.root)).Rectangle (d.coords.chart d.root) x y e m := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  let n := k+1
  let a := d.coords.choice (d.guard n) n
  have diff : Apart (a x) (a y) := by
    refine ⟨d.first n,fun eq => hk ?_⟩
    have e := congrFun eq (⟨k,Nat.lt_succ_self k⟩ : Fin n)
    simpa only [a,Coordinates.choice,Coordinates.head,clip] using e
  obtain ⟨e,l⟩ := d.decides n _ _ diff
  exact ⟨e,d.coords.rectangle (d.included n) x y n l⟩

theorem locality [Finite C] [Nonempty C] :
    ∃ f, (B.restrict (window d.root)).Local (d.coords.chart d.root) f := by
  let f (x y : Z) := if h : x.1 ≠ y.1 then (d.around x y h).choose else Classical.arbitrary C
  refine ⟨f,fun x y h => ?_⟩
  unfold f
  rw [dite_eq_left h]
  exact (d.around x y h).choose_spec

end Decisions

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
