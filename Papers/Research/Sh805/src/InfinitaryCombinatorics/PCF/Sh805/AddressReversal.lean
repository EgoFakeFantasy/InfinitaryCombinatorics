import InfinitaryCombinatorics.PCF.Sh805.AddressTables
import InfinitaryCombinatorics.PCF.Sh805.ColourTests
import InfinitaryCombinatorics.PCF.Sh805.RowFloors

/-!
# Transfer and reversed true readings of the original rows

A pointwise comparison of the factors is not a comparison of the
true cofinalities.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section FixedAddressPullback

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}

theorem ClubReading.compose {f : Point δ → Cardinal.{u}} (h : ClubReading f)
    (s : Point δ → Point δ) : ClubReading (f ∘ s) :=
  ⟨fun _ => h.regular _,fun _ => h.prog _⟩

theorem ClubReading.recover {f g : Point δ → Cardinal.{u}}
    (h : ClubReading f) (hg : ClubReading g)
    (hu : U.IsUltrafilterDual) (hw : ∀ j, (W j).IsUltrafilterDual)
    (he : U.Eventually fun j => HasTrueCofinality (frame f (W j)) (length (g j)))
    (ht : HasTrueCofinality (frame f (U.fubini W)) (length τ)) :
    HasTrueCofinality (frame g U) (length τ) := by
  obtain ⟨γ,_,hv⟩ := hg.realize hu
  have hx : γ = τ := unique_tcf _ (h.sum hg hu hw he hv) ht
  exact hx ▸ hv

theorem ActualAddressTable.used (t : ActualAddressTable k μ T W s)
    (h : CutRowData k μ G C) (v : LateCutKernel k E T a W)
    (w : CutLaw T i U) (ht : HasTrueCofinality
      (frame (horizontalRow k (n+1)) (U.fubini W)) (length τ)) (hb : τ < μ) :
    U.Eventually fun j => HasTrueCofinality (frame (horizontalRow k (n+1)) (W j))
      (length (finStep (k (s n j)) (n+1))) ∧ finStep (k (s n j)) (n+1) ≤ τ := by
  have hw := h.reading (n+1)
  have hu := inner_le_sum_reading hw.regular hw.prog v.ultra w.ultra ht
  apply U.eventually_mono (U.eventually_and w.sites hu)
  intro j hj
  obtain ⟨γ,_,ht⟩ := hw.realize (v.ultra j)
  have hle := hj.2 _ ht
  rw [t n j hj.1.1 γ (hle.trans_lt hb) ht]
  exact ⟨ht,hle⟩

end FixedAddressPullback

section DelayedReading

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}

structure DelayedReading (k : Point δ → Cardinal.{u})
    (W : Point δ → Ideal (Point δ)) (s : ℕ → Point δ → Point δ)
    (i : Point δ) (U : Ideal (Point δ)) (n r : ℕ) (ν : Cardinal.{u}) : Prop where
  level : n ≤ r
  direct : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length ν)
  large : finStep (omegaStep (k i)) (n+1) ≤ ν
  summed : HasTrueCofinality (frame (horizontalRow k (n+1)) (U.fubini W))
    (length (finStep (k i) (r+1)))
  delayed : HasTrueCofinality (frame (horizontalRow k (n+1) ∘ s n) U)
    (length (finStep (k i) (r+1)))
  addresses : U.Eventually fun j => j < s n j ∧ s n j < i ∧ omegaStep (k j) ≤ k (s n j) ∧
    HasTrueCofinality (frame (horizontalRow k (n+1)) (W j)) (length (finStep (k (s n j)) (n+1)))

end DelayedReading

section DelayedReadingTransfer

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}

theorem LateCutKernel.reverse (v : LateCutKernel k E T a W)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G E d)
    (hd : δ.IsRegular) (t : ActualAddressTable k μ T W s)
    (hi : i ∉ lateFront k E) (hs : ClosedAddresses s i)
    (u : U ∈ HighContact k T b i) (m : ℕ) :
    ∃ n ≥ m, ∃ r ν, DelayedReading k W s i U n r ν := by
  obtain ⟨w,hcf,τ,_,_,hh⟩ := u
  obtain ⟨n,hn,r,hr,ht⟩ := h.short_unbounded q hd (v.sum w) hcf hi (max m (max a b))
  obtain ⟨hm,hab⟩ := max_le_iff.mp hn
  obtain ⟨ha,hb⟩ := max_le_iff.mp hab
  obtain ⟨ν,_,hv,hl⟩ := hh n hb
  have hμ : finStep (k i) (r+1) < μ :=
    (finStep_lt_omegaStep _ _).trans ((Order.lt_succ _).trans (q.small_entry h hd (i,0)))
  have hu := t.used h v w ht hμ
  have hh' := h.reading (n+1)
  refine ⟨n,hm,r,ν,hr,hv,hl,ht,hh'.recover (hh'.compose (s n)) w.ultra v.ultra
    (U.eventually_mono hu fun _ hj => hj.1) ht,?_⟩
  apply U.eventually_mono (U.eventually_and w.sites hu)
  intro j hj
  have hgap := v.address_gap h t hj.1.1 ha hj.2.1 (hj.2.2.trans_lt hμ)
  exact ⟨hgap.1,hs n j hj.1.2,hgap.2,hj.2.1⟩

end DelayedReadingTransfer

section ReversalSystem

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}

structure ReversalSystem (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (E T D : Set (Point δ)) (a : ℕ) (W : Point δ → Ideal (Point δ))
    (s : ℕ → Point δ → Point δ) : Prop where
  source : PcfProject.Stationary E
  middle : PcfProject.Stationary T
  inner : LateCutKernel k E T a W
  table : ActualAddressTable k μ T W s
  club : IsClub D
  closedAt : ∀ i ∈ D, ClosedAddresses s i
  robust : ∀ S ⊆ T, PcfProject.Stationary S →
    PcfProject.Stationary ((lateFront k S \ lateFront k E) ∩ D)
  reverse : ∀ i ∈ D, i ∉ lateFront k E → ∀ b U, U ∈ HighContact k T b i →
    ∀ m : ℕ, ∃ n ≥ m, ∃ r ν, DelayedReading k W s i U n r ν

theorem ReversalSystem.witness (v : ReversalSystem k μ E T D a W s)
    (hS : S ⊆ T) (hs : PcfProject.Stationary S) :
    PcfProject.Stationary {i ∈ D | ∃ U b, U ∈ HighContact k S b i ∧
        ∀ m : ℕ, ∃ n ≥ m, ∃ r ν, DelayedReading k W s i U n r ν} := by
  apply stationary_mono _ (v.robust S hS hs)
  intro i hi
  obtain ⟨U,b,hb⟩ := lateFront.mem_iff.mp hi.1.1
  exact ⟨hi.2,U,b,hb,v.reverse i hi.2 hi.1.2 b U ⟨hb.1.enlarge hS,hb.2⟩⟩

end ReversalSystem

section ReversalAlternatives

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}

theorem FiniteRowClub.reversal_alternatives (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    CutSelfReturn (allLateCuts k) hd hu ∨
      ∃ C E G d T D a W s, CutRowData k μ G C ∧ TracePlateau k μ G E d ∧
        ReversalSystem k μ E T D a W s := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨C,E,G,d,T,h,q,hT,ht,hr⟩ := hf.second_difference hm hd hu hk hb hg hc he hw hbad hn
  obtain ⟨S,hS,hs,a,W,v⟩ := lateFront.kernel hd hu hT ht
  obtain ⟨s,t⟩ := v.table h q
  obtain ⟨D,hD,hcl⟩ := closedAddresses_club hd hu s
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  exact ⟨C,E,G,d,S,D,a,W,s,h,q,q.stationary,hs,v,t,hD,hcl,
    fun H hH hh => stationary_inter_isClub hco (hr H (hH.trans hS) hh) hD,
    fun i hi h' _ _ u => v.reverse h q hd t h' (hcl i hi) u⟩

end ReversalAlternatives

end InfinitaryCombinatorics.PCF
