import InfinitaryCombinatorics.PCF.ThresholdScale

/-!
# Below the common threshold both exterior jumps are forced
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

theorem RectangleFloor.threshold_dip (q : RectangleFloor k K ρ (c 0))
    (z : RowThreshold k t c σ) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hρ : ρ < σ) :
    FloorDip k K ρ (c 0) := by
  rcases lt_or_ge ρ (horizontalRow k 0 t) with hl|_
  · exact q.dip h p he hl
  obtain ⟨b,hb⟩ := z.misses p h hρ
  let R := floorSites (G ρ) b
  let J := K.localize R
  have hj : J.IsProper := q.domain h b
  have hkj : K.Le J := K.le_localize R
  have hl := Ideal.le_trans he hkj
  have hm : J.Eventually R := K.subset_small K.empty_small fun _ hh => hh.1 hh.2
  obtain ⟨f,hf,hh⟩ := first_floor_hit hm (fun m h' => hl _ (hb m h'))
  have hz := p.floor_ends h hl (hρ.trans_le (z.upper _ z.least.1))
  obtain ⟨g,hg,hw⟩ := divergent_last_fibre (D := fun j n => (j,n+1) ∈ G ρ) hz
    (J.eventually_mono hh fun _ hx => hx.1) hf
  refine ⟨R,f,g,(K.localize_isProper_iff R).mp hj,?_,q.left_wall h hj hkj hf hh,
    q.right_wall h hj hkj hg hw⟩
  exact J.eventually_mono (J.eventually_and hh hw) fun j hx =>
    le_of_not_gt fun hn => hx.2.2 _ hn hx.1.1

/-- At the horizontal minimum itself unboundedly many late rows
suffice. The whole set of late rows need not have one tcf. -/
theorem RectangleFloor.threshold_wall (q : RectangleFloor k K σ (c 0))
    (z : RowThreshold k t c σ) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (ht : σ < c 0) :
    ∃ g, FloorWall k K σ (c 0) true g := by
  have hf := p.floor_ends h he ht
  have hh (n : ℕ) : K.Eventually fun j => ∃ m ≥ n, (j,m+1) ∈ G σ := by
    obtain ⟨m,hm,hn⟩ := z.cofinal p h n
    exact K.eventually_mono (he _ hm : K.Eventually fun j => (j,a+m+1) ∈ G σ)
      fun _ h' => ⟨a+m,hn.trans (Nat.le_add_left _ _),h'⟩
  obtain ⟨f,hd,hm⟩ := divergent_graph_of_rectangular_hit hh hf
  obtain ⟨g,hg,hw⟩ := divergent_last_fibre (D := fun j n => (j,n+1) ∈ G σ) hf hm hd
  exact ⟨g,q.right_wall h q.proper (fun _ h' => h') hg hw⟩

end InfinitaryCombinatorics.PCF
