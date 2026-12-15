import InfinitaryCombinatorics.PCF.UpperBarrier

/-!
# Countably cofinal cuts forced by finite terminal values

The cofinality of the ambient singular is arbitrary uncountable.
The countability here is derived for a selected cut; it is not
put into the statement as a hypothesis.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)} {m n : ℕ}

variable {hi : ∃ t, t < i}

theorem CutLaw.finiteWindow (h : CutLaw C i U) (hm : μ.IsSingular)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hb : ∀ j, k j < μ)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hlim : Order.IsSuccLimit i) (hi' : ∃ t, t < i) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length (finStep (k i) (m+1)))) :
    ∃ X ⊆ C ∩ Iio i, U.Eventually X ∧
      FiniteWindow k (cutWindow X i hi') (k i) m := by
  obtain ⟨Y,hy,hy',hV⟩ := h.window hk hp hc hg hlim hi' hs ht
  refine ⟨Y,hy,hy',cutWindow.positive h hy',hk,hp,hw,hV,?_,?_⟩
  · exact fun _ hv hl f _ ht' => (cutWindow.law hv hl hy).1.lower hc hg hlim hs
      (fun j => finStep_regular (hk j) (f j)) (fun _ => lt_finStep_succ _ _) ht'
  exact fun _ hv hl n _ ht' => (cutWindow.law hv hl hy).1.pure
    hm hk hb hc hg hlim hs hr n ht'

theorem cutWindow.countable (hp : (cutWindow X i hi).IsProper)
    {g : Point δ → ℕ} (hd : HeightDiverges (cutWindow X i hi) g) :
    ∃ t : ℕ → Point δ, (∀ n, t n < i) ∧ ∀ j < i, ∃ n, j < t n := by
  have hb (n : ℕ) : ∃ x < i, ∀ j ∈ X, x < j → n < g j := by
    obtain ⟨x,hx,ht⟩ := hd n
    exact ⟨x,hx,fun j hj h => not_not.mp (ht j hj h)⟩
  choose t ht h using hb
  refine ⟨t,ht,?_⟩
  intro j hj
  by_contra! hn
  apply hp
  refine ⟨j,hj,fun y hy he _ => ?_⟩
  exact (lt_irrefl (g y)) (h (g y) y hy ((hn _).trans_lt he))

theorem cutWindow.countable_presentation (hp : (cutWindow X i hi).IsProper)
    {g : Point δ → ℕ} (hd : HeightDiverges (cutWindow X i hi) g) :
    ∃ P : ℕ → Point δ → Prop,
      ∀ V : Ideal (Point δ), (cutWindow X i hi).Le V ↔ ∀ n, V.Eventually (P n) := by
  obtain ⟨t,ht,h⟩ := countable hp hd
  refine ⟨fun n j => j ∈ X ∧ t n < j,fun V => ⟨?_,?_⟩⟩
  · exact fun hl n => hl _ ⟨t n,ht n,fun _ hj he hn => hn ⟨hj,he⟩⟩
  rintro he S ⟨x,hx,hs⟩
  obtain ⟨n,hn⟩ := h x hx
  exact V.subset_small (he n) fun j hj h' => hs j h'.1 (hn.trans h'.2) hj

end InfinitaryCombinatorics.PCF
