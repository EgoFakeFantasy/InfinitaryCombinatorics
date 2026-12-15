import InfinitaryCombinatorics.PCF.HeightSiteCone

/-!
# A fixed-law dichotomy for finite packets

The decision is made after both the law and the admissibility
constraint are specified. Success gives every sufficiently high
admissible graph on that law. Failure yields a cofinal increasing
sequence whose *actual* source cofinalities strictly increase.
The packet map need not be readjusted in either case.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ θ κ : Cardinal.{u}}
  {C T : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}

/-- The width is that of the prescribed support, not the
cofinality of the height order. -/
theorem FinitePacketMap.prescribed_law (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hθ : HeightCofinality U θ) (hk' : ℵ₀ ≤ κ) (hT : U.Eventually T)
    (hw' : #T ≤ κ) (hi' : ∀ i, κ ≤ k i) (P : (I → ℕ) → Prop) :
    HeightCone U P (JointHeightValue k F p U τ) ∨
    ∃ f b, RisingSpectrum (rowArray k) (fun i n => (i,n+1)) U P κ θ τ f b := by
  let r (i : I) (n : ℕ) := (i,n+1)
  let e (x : T × ℕ) := (x.1.val,x.2)
  have hr := rowArray_regular hk
  have ha := rowArray_progressive hk hp
  have hload : #(range e) ≤ κ := by
    apply (mk_range_le (f := e)).trans
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' hw' hk').trans_eq (mul_eq_self hk')
  have hi (x : I × ℕ) : #I < rowArray k x := by
    rcases x with ⟨i,_|n⟩
    · exact (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp i).trans (lt_finStep_succ _ n)
  have hwid (x : I × ℕ) : κ < rowArray k x := by
    rcases x with ⟨i,_|n⟩
    · exact (hi' i).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hi' i).trans_lt (lt_finStep_succ _ n)
  have hev := h.eventually hk hp hB hu hc ht
  obtain ⟨d,hd⟩ := heightCone_of_eventual_tail (D := fun i n =>
    p i n ∈ F n ∧ packetCoord p i n ∈ B τ ∧
      r i n ∈ B (rowArray k (packetCoord p i n))) hev
  have hbig : HeightCone U P (fun g =>
      (heightLaw U r g).Eventually (range e ∩ B τ : Set (I × ℕ))) := by
    refine ⟨d,fun g _ hg => U.eventually_mono (U.eventually_and hT (hd g hg)) ?_⟩
    intro i hi
    exact ⟨⟨⟨⟨i,hi.1⟩,g i+1⟩,rfl⟩,hB.transitive τ _ hi.2.2.1 hi.2.2.2⟩
  rcases height_dichotomy hθ hu hk' hload hr hwid ha hB hbig
      (raw_height_lower_cone hk hp hw hB hu ht P) with ⟨d',hd'⟩ | hbad
  · left
    refine ⟨fun i => max (d i) (d' i),fun g hg he => ?_⟩
    have h₁ := hd g (U.eventually_mono he fun _ p => (le_max_left _ _).trans_lt p)
    have h₂ := hd' g hg (U.eventually_mono he fun _ p => (le_max_right _ _).trans_lt p)
    have h₃ := (readout_tcf_iff (fun i => r i (g i)) hr hi hu τ).mp h₂
    exact ⟨U.eventually_mono h₁ fun _ p => p.1,h₃,
      hB.tcf_sandwich (y := fun i => packetCoord p i (g i)) hr hi hu h₃
        (U.eventually_mono h₁ fun _ p => ⟨p.2.2,p.2.1⟩)⟩
  exact Or.inr hbad

end InfinitaryCombinatorics.PCF
