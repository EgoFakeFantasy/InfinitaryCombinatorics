import InfinitaryCombinatorics.PCF.TailKernel

/-!
# A rightmost cut for a missing value

Take the least site whose final segment can no longer read τ.
Every strict interval up to it still reads τ. Neither a choice of
a normal filter nor a cardinal bound on all of PCF is needed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

structure RightmostCut (a : Point δ → Cardinal.{u}) (T : Set (Point δ))
    (τ : Cardinal.{u}) (q : Point δ) : Prop where
  inactive : ¬ OnSupport a (T ∩ Ici q) τ
  active : ∀ j < q, OnSupport a ((T ∩ Iio q) ∩ Ioi j) τ

theorem OnSupport.rightmost (ht : OnSupport a (T ∩ Ici i) τ)
    (hn : τ ∉ range a) (hr : ∀ j, (a j).IsRegular)
    (hb : ∃ t, ∀ j ≥ t, τ < a j) : ∃ q > i, RightmostCut a T τ q := by
  let A := {t | ¬ OnSupport a (T ∩ Ici t) τ}
  have ha : A.Nonempty := by
    obtain ⟨t,ha⟩ := hb
    refine ⟨t,?_⟩
    intro hx
    obtain ⟨j,hj,hle⟩ := hx.lower hr
    exact hle.not_gt (ha _ hj.2)
  obtain ⟨q,hq,hmin⟩ := wellFounded_lt.has_min A ha
  have hi : i < q := lt_of_not_ge fun h =>
    hq (ht.mono fun _ hj => ⟨hj.1,h.trans hj.2⟩)
  refine ⟨q,hi,hq,?_⟩
  intro j hj
  have h : OnSupport a (T ∩ Ici j) τ :=
    Classical.byContradiction fun hc => hmin _ hc hj
  have h' := (h.point_or_erase hr j).resolve_left fun h => hn ⟨j,h.2⟩
  rcases h'.split (Ici q) with h''|h''
  · exact (hq (h''.mono fun _ hx => ⟨hx.1.1.1,hx.2⟩)).elim
  apply h''.mono
  intro t hx
  exact ⟨⟨hx.1.1.1,show t < q from lt_of_not_ge (show ¬q ≤ t from hx.2)⟩,
    show j < t from lt_of_le_of_ne (show j ≤ t from hx.1.1.2)
    (fun e => hx.1.2 (e.symm : t = j))⟩

theorem RightmostCut.unbounded (h : RightmostCut a T τ q)
    (hr : ∀ j, (a j).IsRegular) (hi : i < q) :
    q ∈ StrictLimitPoints T := by
  refine ⟨⟨i,hi⟩,?_⟩
  intro j hj
  obtain ⟨s,hs,_⟩ := (h.active _ hj).lower hr
  exact ⟨s,hs.1.1,hs.2,hs.1.2⟩


end InfinitaryCombinatorics.PCF
