import InfinitaryCombinatorics.Principles.MorassTwo.Amalgamation

/-! # Simplified gap-two morasses

We use three small well orders. The outer stages have type `A`. All
truncations belong to *one* lower diagram with levels in `X` and labels in
`Y`. The top of this diagram simultaneously supplies the second successor.
See Irrgang, *Forcings constructed along morasses*, §2, pp. 5–7.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u

variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable (M : MorassDiagram X Y)

/-- Combinatorial laws, separated from sizes for use with internal
cardinals. The limit condition on two embeddings is stated with equal
sources. `Stages.mixed` proves its mixed-source form. -/
structure Stages (A : Type u) [LinearOrder A] where
  θ : A → X
  F : ∀ i j : A, Set (Embedding M (θ i) (θ j))
  compose : ∀ {i j k f g}, i < j → j < k → f ∈ F i j → g ∈ F j k →
    Embedding.thenMap f g ∈ F i k
  factor : ∀ {i j k h}, i < j → j < k → h ∈ F i k →
    ∃ f ∈ F i j, ∃ g ∈ F j k, h = Embedding.thenMap f g
  successor : ∀ {i j}, LastBefore i j → Amalgamation (F i j)
  directed : ∀ {i k f g}, i < k → (¬ ∃ j, LastBefore j k) → f ∈ F i k → g ∈ F i k →
    ∃ j, i < j ∧ j < k ∧ ∃ r ∈ F j k, ∃ p ∈ F i j, ∃ q ∈ F i j,
      f = Embedding.thenMap p r ∧ g = Embedding.thenMap q r
  level_cover : ∀ {i k}, i < k → (¬ ∃ j, LastBefore j k) →
    ∀ x < θ k, ∃ j, j < k ∧ ∃ f ∈ F j k, ∃ y < θ j, Embedding.level f y = x
  point_cover : ∀ {i k}, i < k → (¬ ∃ j, LastBefore j k) →
    ∀ x : Point M, x.level ≤ θ k →
      ∃ j, j < k ∧ ∃ f ∈ F j k, ∃ y : Point M, y.level ≤ θ j ∧ Embedding.point f y = x
  arrow_cover : ∀ {i k}, i < k → (¬ ∃ j, LastBefore j k) →
    ∀ x : Arrow M, x.dst ≤ θ k →
      ∃ j, j < k ∧ ∃ f ∈ F j k, ∃ y : Arrow M, y.dst ≤ θ j ∧ Embedding.arrow f y = x

namespace Stages
variable {M} (S : Stages M A)

section Sizes

variable [WellFoundedLT X] [WellFoundedLT Y] [WellFoundedLT A]
  [OrderBot X] [OrderTop X] [OrderTop A]

/-- The full size clauses. For an initial segment of a well order,
cardinality below `κ` is equivalent to order type below `κ.ord`.
The first stage is nonempty. We impose no additional normalization
on its height. -/
structure Simplified (κ : Cardinal.{u}) : Prop where
  regular : κ.IsRegular
  uncountable : ℵ₀ < κ
  height : Ordinal.type (fun i j : Iio (⊤ : A) => i < j) = κ.ord
  lower : M.Simplified (Order.succ κ)
  low : ∀ i : X, #(Iio i) < κ → #(M.L i) < κ
  top : S.θ ⊤ = ⊤
  narrow : ∀ i < ⊤, (Iio (S.θ i)).Nonempty ∧ #(Iio (S.θ i)) < κ
  small : ∀ i j, i < j → j < ⊤ → #(S.F i j) < κ

variable {S} {κ : Cardinal.{u}}

/-- The same terminal stage realizes both required heights. -/
theorem Simplified.terminal (h : S.Simplified κ) :
    Ordinal.type (fun i j : Iio (S.θ ⊤) => i < j) = (Order.succ κ).ord ∧
    Ordinal.type (fun x y : M.L (S.θ ⊤) => x < y) = (Order.succ (Order.succ κ)).ord := by
  rw [h.top]
  exact ⟨h.lower.height,h.lower.terminal⟩

theorem Simplified.small_row (h : S.Simplified κ) {i : A} (hi : i < ⊤)
    {x : X} (hx : x ≤ S.θ i) : #(M.L x) < κ :=
  h.low _ ((mk_le_mk_of_subset (Iio_subset_Iio hx)).trans_lt (h.narrow i hi).2)

theorem Simplified.small_step (h : S.Simplified κ) {i j : A} (step : LastBefore i j)
    (hj : j < ⊤) : #(M.restrictions (S.θ i) (S.θ j)) < κ := by
  have s := h.small i j step.1 hj
  rw [(S.successor step).width] at s
  exact lt_of_le_of_lt (le_self_add) s

end Sizes

variable {i j k : A}

theorem mixed_aux {f g} (ij : i < j) (jk : j < k) (lim : ¬ ∃ r, LastBefore r k)
    (hf : f ∈ S.F i k) (hg : g ∈ S.F j k) :
    ∃ r, i < r ∧ j < r ∧ r < k ∧ ∃ t ∈ S.F r k, ∃ p ∈ S.F i r, ∃ q ∈ S.F j r,
      f = Embedding.thenMap p t ∧ g = Embedding.thenMap q t := by
  obtain ⟨p,hp,b,hb,rfl⟩ := S.factor ij jk hf
  obtain ⟨r,jr,rk,t,ht,u,hu,q,hq,rfl,rfl⟩ := S.directed jk lim hb hg
  exact ⟨r,ij.trans jr,jr,rk,t,ht,_,S.compose ij jr hp hu,q,hq,(p.assoc u t).symm,rfl⟩

/-- One common final factor for two embeddings, even if they have
different sources. Equality includes all three components. -/
theorem mixed {f g} (ik : i < k) (jk : j < k) (lim : ¬ ∃ r, LastBefore r k)
    (hf : f ∈ S.F i k) (hg : g ∈ S.F j k) :
    ∃ r, i < r ∧ j < r ∧ r < k ∧ ∃ t ∈ S.F r k, ∃ p ∈ S.F i r, ∃ q ∈ S.F j r,
      f = Embedding.thenMap p t ∧ g = Embedding.thenMap q t := by
  rcases lt_trichotomy i j with l|rfl|l
  · exact S.mixed_aux l jk lim hf hg
  · obtain ⟨r,ir,w⟩ := S.directed ik lim hf hg
    exact ⟨r,ir,ir,w⟩
  obtain ⟨r,jr,ir,rk,t,ht,q,hq,p,hp,eg,ef⟩ := S.mixed_aux l ik lim hg hf
  exact ⟨r,ir,jr,rk,t,ht,p,hp,q,hq,ef,eg⟩

variable [WellFoundedLT A]

/-- Irrgang Lemma 2.4 at all heights, including the terminal height. -/
theorem agree {k : A} : ∀ {i f g x y}, i < k → f ∈ S.F i k → g ∈ S.F i k →
    x < S.θ i → y < S.θ i → Embedding.level f x = Embedding.level g y →
      x = y ∧ Embedding.Agree f g x := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    intro i f g x y ik hf hg hx hy e
    by_cases lim : ∃ r, LastBefore r k
    · obtain ⟨j,hj⟩ := lim
      rcases (hj.2 i ik).eq_or_lt with rfl | ij
      · exact (S.successor hj).agree hf hg hx hy e
      obtain ⟨p,hp,u,hu,rfl⟩ := S.factor ij hj.1 hf
      obtain ⟨q,hq,v,hv,rfl⟩ := S.factor ij hj.1 hg
      rw [Embedding.then_level _ _ hx.le, Embedding.then_level _ _ hy.le] at e
      obtain ⟨eq,uv⟩ := (S.successor hj).agree hu hv (p.lt hx) (q.lt hy) e
      obtain ⟨rfl,pq⟩ := ih j hj.1 ij hp hq hx hy eq
      exact ⟨rfl,pq.thenMap hx.le uv⟩
    obtain ⟨j,ij,jk,u,hu,p,hp,q,hq,rfl,rfl⟩ := S.directed ik lim hf hg
    rw [Embedding.then_level _ _ hx.le, Embedding.then_level _ _ hy.le] at e
    have eq := u.strict.injOn (p.le hx.le) (q.le hy.le) e
    obtain ⟨rfl,pq⟩ := ih j jk ij hp hq hx hy eq
    exact ⟨rfl,pq.thenMap hx.le (u.agree_refl _)⟩

end Stages
end InfinitaryCombinatorics.MorassTwo
