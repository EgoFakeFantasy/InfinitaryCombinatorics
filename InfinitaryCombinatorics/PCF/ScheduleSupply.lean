import InfinitaryCombinatorics.PCF.ScheduledLift

/-!
# Simultaneous compression for club, tail and arbitrary row tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

theorem ClubReservoir.schedules_over (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (q : TracePlateau k μ G E d)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hv : V.IsUltrafilterDual)
    (hs : ((pointNS hd h.uncountable).localize E).Le V)
    (hK : K.IsUltrafilterDual) (hl' : (cutFiberIdeal P hd h.uncountable).Le K)
    (hc : K.fubini CutFiber.law = V)
    (H : J → Point δ → ℕ) (hj : #J ≤ δ)
    {F B : J → Set (Point δ)} (hF : ∀ j, IsClub (F j)) (hB : ∀ j, V.Eventually (B j)) :
    ∃ (Y : Type u) (e : Y → CutFiber P) (D : Ideal Y)
      (z : J → Y → Cardinal.{u}) (s : ℕ → Y → Cardinal.{u}),
      D.pushforward (CutFiber.site ∘ e) = K.pushforward CutFiber.site ∧
      ScheduledLift k V H F B e D z s := by
  obtain ⟨c,g,hg⟩ := h.row_codes
  let R : J ⊕ Point δ → Point δ → ℕ := Sum.elim H (fun i _ => g i)
  let A : J ⊕ Point δ → Set (Point δ) := Sum.elim F Ici
  let L : J ⊕ Point δ → Set (Point δ) := Sum.elim B (fun _ => univ)
  have hr : #(J ⊕ Point δ) ≤ δ := by
    rw [mk_sum,lift_id,lift_id,mk_ord_toType]
    exact (add_le_add hj (le_refl δ)).trans_eq (add_eq_self h.uncountable.le)
  have ha : ∀ j, IsClub (A j) := by
    rintro (j|i)
    · exact hF j
    exact isClub_Ici i
  have hl : ∀ j, V.Eventually (L j) := by
    rintro (j|i)
    · exact hB j
    exact V.eventually_of_forall fun _ => trivial
  obtain ⟨Y,e,D,t,hY,hD,hπ,ht⟩ := w.region h hd q he hv hs hK hl' hc R hr ha hl
  refine ⟨Y,e,D,t ∘ Sum.inl,fun n => t (.inr (c n)),hπ,hY,hD,
    fun i => D.eventually_mono (ht (.inr i)).1 (fun _ hx => hx.1),
    fun j => (ht (.inl j)).1,fun j => (ht (.inl j)).2,?_⟩
  intro m
  have hm : R (.inr (c m)) = (fun _ => m) := funext fun _ => hg m
  exact hm ▸ (ht (.inr (c m))).2

end InfinitaryCombinatorics.PCF
