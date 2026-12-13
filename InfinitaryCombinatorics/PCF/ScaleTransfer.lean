import InfinitaryCombinatorics.PCF.ScalePoints

namespace InfinitaryCombinatorics.PCF
open Set Cardinal
universe u
variable {I X : Type u} [LinearOrder I] [LinearOrder X] {a : I → Cardinal.{u}}

theorem TailLT.trans {f g h : Section a} (hfg : TailLT f g) (hgh : TailLT g h) :
    TailLT f h := by
  obtain ⟨i,hi⟩ := hfg
  obtain ⟨j,hj⟩ := hgh
  exact ⟨max i j,fun k hk => (hi k (max_le_iff.mp hk).1).trans (hj k (max_le_iff.mp hk).2)⟩

variable [NoMaxOrder X]

theorem TailScale.interleave (F G : TailScale a X) :
    ∃ t : X → X, ∀ x, x < t x ∧ TailLT (F.seq x) (G.seq (t x)) ∧
      TailLT (G.seq x) (F.seq (t x)) := by
  have step (x : X) : ∃ y, x < y ∧ TailLT (F.seq x) (G.seq y) ∧ TailLT (G.seq x) (F.seq y) := by
    obtain ⟨b,hb⟩ := G.cofinal (F.seq x)
    obtain ⟨c,hc⟩ := F.cofinal (G.seq x)
    obtain ⟨y,hy⟩ := exists_gt (max x (max b c))
    rw [max_lt_iff,max_lt_iff] at hy
    exact ⟨y,hy.1,hb.trans (G.increasing hy.2.1),hc.trans (F.increasing hy.2.2)⟩
  choose t ht using step
  exact ⟨t,ht⟩

variable [WellFoundedLT X]

/-- On a club the two scales on the same product have identical good
points at all relevant cofinalities. -/
theorem TailScale.agree_club (F G : TailScale a X) (hc : Order.cof X ≠ ℵ₀)
    (hs : PcfProject.SmallInitialSegments (alpha := X)) :
    ∃ C : Set X, IsClub C ∧ ∀ δ ∈ C, #I < Order.cof (Iio δ) →
      (GoodAt F.seq δ ↔ GoodAt G.seq δ) := by
  obtain ⟨t,ht⟩ := F.interleave G
  choose u hu using fun x => exists_gt (t x)
  have h := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc hs
    (fun x => Ici (u x)) (fun _ => PcfProject.isClub_Ici _)
  refine ⟨_,h,fun δ hδ hcf => ?_⟩
  have sub (x : Iio δ) : t x.val < δ := (hu _).trans_le (hδ _ x.property)
  let v (x : Iio δ) : Iio δ := ⟨t x.val,sub x⟩
  have hv (x) : x < v x := (ht x.val).1
  letI : NoMaxOrder (Iio δ) := ⟨fun x => ⟨v x,hv x⟩⟩
  exact ⟨fun hF => Good.transfer hF hcf
    (fun x => ⟨v x,(hv x).le,(ht x.val).2.1⟩) (fun x => ⟨v x,(ht x.val).2.2⟩)
    (fun _ _ h => F.increasing h),
    fun hG => Good.transfer hG hcf
    (fun x => ⟨v x,(hv x).le,(ht x.val).2.2⟩) (fun x => ⟨v x,(ht x.val).2.1⟩)
    (fun _ _ h => G.increasing h)⟩

theorem TailScale.exclusion (F G : TailScale a X) (hc : Order.cof X ≠ ℵ₀)
    (hs : PcfProject.SmallInitialSegments (alpha := X)) (hf : GoodScale F.seq)
    (hg : BadScale G.seq) : False := by
  obtain ⟨C,hC,h⟩ := F.agree_club G hc hs
  obtain ⟨D,hD,hd⟩ := hf
  exact hg ⟨C ∩ D,hC.inter hc hD,fun δ hδ hcf =>
    (h δ hδ.1 hcf).mp (hd δ hδ.2 hcf)⟩

end InfinitaryCombinatorics.PCF
