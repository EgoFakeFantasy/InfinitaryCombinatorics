import InfinitaryCombinatorics.PCF.GapScreen

/-!
# Every low label passes the two section tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}
  {M N : Set ℕ} {d m : ℕ} {W : Ideal (Point δ × ℕ)}

/-- Late height, then late station: this is a true-row argument,
not a comparison between different ultraproducts. -/
theorem FirstGapLadder.height_first (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hv : ν < omegaStep (k t)) :
    ∃ b, ∀ y ≥ b, ∃ r, ∀ x ≥ r, (e x,a+y+1) ∉ G ν := by
  obtain ⟨b,hb⟩ := uniform_finStep_cross ν
  refine ⟨b,fun y hy => ?_⟩
  have hν := (hb _ (hy.trans (Nat.le_add_left y a)) _ hv).trans_le (p.lower y)
  exact (p.slot_screen h (y+1)).2 ν hν

/-- Late station, then late height: this uses the original vertical
pp equality at that very station. Its threshold may depend on it. -/
theorem FirstGapLadder.station_first (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hv : ν < c 0) :
    ∃ b, ∀ x ≥ b, ∃ r, ∀ y ≥ r, (e x,a+y+1) ∉ G ν := by
  obtain ⟨b,hb⟩ := (p.slot_screen h 0).2 _ hv
  refine ⟨b,fun x hx => ?_⟩
  obtain ⟨d,hd⟩ := h.system.block_agreement h.aleph h.size h.vertical ν (e x)
  exact ⟨d,fun y hy he => hb _ hx
    ((hd (e x) rfl _ (hy.trans (Nat.le_add_left _ _))).mp he)⟩

theorem FirstGapLadder.axes (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (ν : Cardinal.{u}) :
    ∃ b, ∀ x ≥ b, ∃ r, ∀ y ≥ r,
      (ν < omegaStep (k t) → (e x,a+y+1) ∉ G ν) ∧
      (ν < omegaStep (k t) → (e y,a+x+1) ∉ G ν) := by
  by_cases hv : ν < omegaStep (k t)
  · have hv' : ν < c 0 := (hv.trans (Order.lt_succ _)).trans_le p.large
    obtain ⟨d,hd⟩ := p.station_first h hv'
    obtain ⟨b,hb⟩ := p.height_first h hv
    refine ⟨max d b,fun x hx => ?_⟩
    obtain ⟨u,hu⟩ := hd x (le_of_max_le_left hx)
    obtain ⟨v,hv⟩ := hb x (le_of_max_le_right hx)
    exact ⟨max u v,fun y hy => ⟨fun _ => hu _ (le_of_max_le_left hy),
      fun _ => hv _ (le_of_max_le_right hy)⟩⟩
  exact ⟨0,fun _ _ => ⟨0,fun _ _ => ⟨fun h' => (hv h').elim,fun h' => (hv h').elim⟩⟩⟩

end InfinitaryCombinatorics.PCF
