import InfinitaryCombinatorics.PCF.ObservedColumn

/-!
# Finite ceilings on arbitrary source prefixes, without a stationary source
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
theorem ObservedColumn.exists_height (h : ObservedColumn k μ G S X d n)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hl : i ∈ StrictLimitPoints X) :
    ∃ m ≥ n, TailRowLevel k X i n m := by
  obtain ⟨U,hu⟩ := prefix_cut_exists hl
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun j => finStep_regular (hk j) n) hu.ultra
  have hb := hu.lower hc hg (h.observer.limit _ hi) (h.observer.plateau.singular _ hi)
    (fun t => finStep_regular (hk t) n) (fun _ => lt_finStep_succ _ n) ht
  obtain ⟨m,hm,rfl⟩ := h.finite_height hk hp hi
    ⟨U,hu.ultra,fun hn => (hu.ultra.small_iff_not_eventually _).mp hn hu.sites,ht⟩ hb
  exact ⟨m,hm,U,hu,ht⟩

/-- Any one realized height suffices. In particular this also bounds
simultaneously the responses to all further restrictions of the input. -/
theorem ObservedColumn.ceiling (h : ObservedColumn k μ G S X d n)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hi : i ∈ S) (he : TailRowLevel k X i n m) :
    ∃ r : ℕ, ∀ q, TailRowLevel k X i n q → q ≤ r := by
  have hs {q} (hh : TailRowLevel k X i n q) :
      OnSupport (pairedRow k (fun _ => n)) (X ∩ Iio i) (finStep (k i) (q+1)) := by
    obtain ⟨U,hu,ht⟩ := hh
    exact ⟨U,hu.ultra,fun hn => (hu.ultra.small_iff_not_eventually _).mp hn hu.sites,ht⟩
  have hx : (X ∩ Iio i).Nonempty := by
    obtain ⟨U,hu,_⟩ := he
    by_contra hn
    exact hu.ultra.1.not_eventually_of_forall_not (fun j hj => hn ⟨j,hj⟩) hu.sites
  obtain ⟨τ,hτ,hmax,_⟩ := support_maximum (a := pairedRow k (fun _ => n))
    (fun j => finStep_regular (hk j) n) (fun j => (hp j).trans (lt_finStep_succ _ n)) hx
  obtain ⟨r,_,heq⟩ := h.finite_height hk hp hi hτ
    ((lt_finStep_succ _ m).trans_le (hmax _ (hs he)))
  exact ⟨r,fun s hy => Nat.le_of_succ_le_succ
    ((finStep_strictMono _).le_iff_le.mp ((hmax _ (hs hy)).trans_eq heq))⟩

end InfinitaryCombinatorics.PCF
