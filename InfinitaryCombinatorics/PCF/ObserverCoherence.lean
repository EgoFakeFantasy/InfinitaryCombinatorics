import InfinitaryCombinatorics.PCF.ObserverAtlas

/-!
# Realize the observer atlas from the unshifted tower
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
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
theorem RecurrentPrefixTower.observer_atlas (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (hA : PcfProject.Stationary A) (ha : TowerAddresses k b T A id) :
    ∃ S ⊆ A, ∃ d H, ObserverAtlas k μ G E S H d := by
  letI := point_nonempty hd
  have hk' (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨S,hS,d,L,ho,hL,hc'⟩ := h.observer_family hd hu hk' hp hg hc hR hq he hA ha
  have hsl := stationary_inter_isClub hcf ho.plateau.stationary hL
  obtain ⟨F,hF,hanchor⟩ := row_anchor_club (μ := μ) (k := k) hd hu hk ho.system hsl
    (fun n τ ht hq' => ho.plateau.rows n τ ht (hq'.mono inter_subset_left))
  have hcol := fun n hn => (hc' n hn).1
  refine ⟨S,hS,d,(S ∩ L) ∩ F,ho,fun _ hj => hj.1.1,
    stationary_inter_isClub hcf hsl hF,hcol,fun n hn => (hc' n hn).2.2.finite,
    fun n hn => (hc' n hn).2.2.active,fun n hn => (hc' n hn).2.2.lower,
    fun n hn m hm i hi => (hc' n hn).2.2.read m hm i hi.1,?_,?_⟩
  · intro n hn m hm i hi j hj hji
    obtain ⟨U,hU,ha'⟩ := hanchor i hi.2 j hj hji
    exact ha'.at_value hk' hp ho.system hU.ultra
      ((hc' n hn).2.2.fixed m hm i hi.1 U hU)
      ((finStep_lt_omegaStep _ _).trans ((Order.lt_succ _).trans (ho.below _ hi.1.1)))
  simpa only [inter_assoc] using
    simultaneous_observed_capture hd hu hk' hp hg hc ho hcol (hL.inter hcf hF)

end InfinitaryCombinatorics.PCF
