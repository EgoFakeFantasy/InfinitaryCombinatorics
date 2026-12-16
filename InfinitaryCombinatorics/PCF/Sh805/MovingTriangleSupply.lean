import InfinitaryCombinatorics.PCF.Sh805.ClubScoreTransfer

/-!
# Pull back a prescribed marginal along a family of ultrafilters
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

/-- Impose all large-set requirements of the target before choosing the
outer ultrafilter. No width restriction is needed for this part. -/
def sumDemand {I Z : Type u} (L : Ideal I) (F : I → Ideal Z)
    (V : Ideal Z) : Ideal I where
  Small A := ∃ S, V.Eventually S ∧ L.Small fun i => A i ∧ (F i).Eventually S
  empty_small := ⟨fun _ => True,V.eventually_of_forall fun _ => trivial,
    L.subset_small L.empty_small fun _ h => h.1⟩
  subset_small := by
    rintro A B ⟨S,hS,h⟩ hsub
    exact ⟨S,hS,L.subset_small h fun i hi => ⟨hsub i hi.1,hi.2⟩⟩
  union_small := by
    rintro A B ⟨S,hS,hs⟩ ⟨T,hT,ht⟩
    refine ⟨_,V.eventually_and hS hT,L.subset_small (L.union_small hs ht) ?_⟩
    rintro i ⟨(hi|hi),hw⟩
    · exact Or.inl ⟨hi,(F i).eventually_mono hw fun _ hp => hp.1⟩
    exact Or.inr ⟨hi,(F i).eventually_mono hw fun _ hp => hp.2⟩

theorem sumDemand.above {I Z : Type u} (L : Ideal I) (F : I → Ideal Z)
    (V : Ideal Z) : L.Le (sumDemand L F V) := by
  intro A h
  exact ⟨fun _ => True,V.eventually_of_forall fun _ => trivial,
    L.subset_small h fun _ hi => hi.1⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact lifting through a fixed directed family of inner laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem sumDemand.proper {I Z : Type u} {L : Ideal I} {F : I → Ideal Z}
    {V : Ideal Z} (hF : ∀ i, (F i).IsUltrafilterDual)
    (hv : V.IsUltrafilterDual) (he : (L.fubini F).Le V) : (sumDemand L F V).IsProper := by
  rintro ⟨S,hS,hw⟩
  apply (hv.small_iff_not_eventually _).mp (he S _) hS
  change L.Eventually fun i => (F i).Small S
  refine L.subset_small hw fun i hi => ⟨trivial,?_⟩
  exact ((hF i).small_or_compl_small S).resolve_left hi

theorem sumDemand.lift {I Z : Type u} {L : Ideal I} {F : I → Ideal Z}
    {V : Ideal Z} (hF : ∀ i, (F i).IsUltrafilterDual)
    (hv : V.IsUltrafilterDual) (he : (L.fubini F).Le V) :
    ∃ K : Ideal I, K.IsUltrafilterDual ∧ L.Le K ∧ K.fubini F = V := by
  obtain ⟨K,hK,hle⟩ := exists_ultrafilterDual_ideal_extending _ (proper hF hv he)
  have hle' : V.Le (K.fubini F) := by
    intro S hS
    change K.Eventually fun i => (F i).Small S
    refine hle _ ⟨fun x => ¬ S x,V.subset_small hS fun _ hi => not_not.mp hi,?_⟩
    exact L.subset_small L.empty_small fun i hi =>
      (hi.1 ((F i).subset_small hi.2 fun _ hx h => h hx)).elim
  refine ⟨K,hK,Ideal.le_trans (above _ _ _) hle,Ideal.ext fun S => ⟨?_,hle' S⟩⟩
  intro hs
  exact (hv.small_or_compl_small S).resolve_right fun hn =>
    (hK.fubini F hF).not_small_and_compl_small S ⟨hs,hle' _ hn⟩

end InfinitaryCombinatorics.PCF

/-!
# The domain of genuine indexed cut laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem CutFiber.cut (x : CutFiber P) (w : ClubPressure E P) :
    CutLaw E x.site x.law := w.cut _ _ x.valid

end InfinitaryCombinatorics.PCF

/-!
# The joint club filter on law-coded fibers
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem cutFiberIdeal.site (P : Point δ → Set (Ideal (Point δ))) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) :
    (cutFiberIdeal P hd hu).pushforward CutFiber.site = pressureIdeal P hd hu := by
  refine Ideal.ext fun S => ⟨?_,?_⟩
  · rintro ⟨D,hD,h⟩
    refine ⟨D,hD,?_⟩
    rintro i ⟨hi,V,hV,hV'⟩
    exact h ⟨(i,V),hV⟩ ⟨hi,hV'⟩
  rintro ⟨D,hD,h⟩
  exact ⟨D,hD,fun x hx => h x.site ⟨hx.1,x.law,x.valid,hx.2⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# The full inner marginal is exactly the localized nonstationary ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubReservoir.law (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) :
    (cutFiberIdeal P hd hu).fubini CutFiber.law = (pointNS hd hu).localize (· ∈ E) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  refine Ideal.ext fun S => ⟨?_,?_⟩
  · rintro ⟨D,hD,h⟩
    change ∃ A, IsClub A ∧ ClubAvoids {j | S j ∧ j ∈ E} A
    rw [← not_stationary_iff_exists_club_avoids]
    intro hs
    have hs' : PcfProject.Stationary ({j | S j ∧ j ∈ E} ∩ D) :=
      stationary_inter_isClub hco hs hD
    obtain ⟨i,⟨U,hU,he⟩,hi⟩ := w.full ({j | S j ∧ j ∈ E} ∩ D)
      (fun _ h' => h'.1.2) hs' D hD
    have hd' := U.eventually_mono he fun _ hj => hj.2
    have ht := U.eventually_mono he fun _ hj => hj.1.1
    exact h ⟨(i,U),hU⟩ ⟨hi,hd'⟩
      (fun hh => ((w.cut i U hU).ultra.small_iff_not_eventually S).mp hh ht)
  rintro ⟨D,hD,h⟩
  refine ⟨D,hD,?_⟩
  intro x hx hn
  apply hn
  exact x.law.subset_small (x.law.eventually_and hx.2 (x.cut w.toClubPressure).sites)
    fun j hj hh => h j hh.1 ⟨hj,hh.2.1⟩

end InfinitaryCombinatorics.PCF

/-!
# Lifting any prescribed original club law without changing it
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

/-- The index consists of a cut and a genuine inner law, not merely a cut.
There is no assertion that every preassigned pair law disintegrates. -/
theorem ClubReservoir.lift_source (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hv : V.IsUltrafilterDual)
    (he : ((pointNS hd hu).localize (· ∈ E)).Le V) :
    ∃ K : Ideal (CutFiber P), K.IsUltrafilterDual ∧ (cutFiberIdeal P hd hu).Le K ∧
      (pressureIdeal P hd hu).Le (K.pushforward CutFiber.site) ∧
      K.fubini CutFiber.law = V := by
  rw [← w.law hd hu] at he
  obtain ⟨K,hK,h,hv'⟩ := sumDemand.lift (fun x => (x.cut w.toClubPressure).ultra) hv he
  exact ⟨K,hK,h,cutFiberIdeal.site P hd hu ▸ Ideal.pushforward_mono h CutFiber.site,hv'⟩

end InfinitaryCombinatorics.PCF

/-!
# Compressing the lifted source law to the actual two-coordinate carrier
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def fiberTriangle (P : Point δ → Set (Ideal (Point δ))) (K : Ideal (CutFiber P)) :
    Ideal (Point δ × Point δ) := K.fubini fun x => x.law.pushforward fun j => (x.site,j)

theorem fiberTriangle.ultra (w : ClubPressure E P)
    {K : Ideal (CutFiber P)} (hK : K.IsUltrafilterDual) :
    (fiberTriangle P K).IsUltrafilterDual :=
  hK.fubini _ fun x => (x.cut w).ultra.pushforward _

theorem fiberTriangle.snd (P : Point δ → Set (Ideal (Point δ)))
    (K : Ideal (CutFiber P)) :
    (fiberTriangle P K).pushforward Prod.snd = K.fubini CutFiber.law := rfl

theorem fiberTriangle.fst (w : ClubPressure E P) (K : Ideal (CutFiber P)) :
    (fiberTriangle P K).pushforward Prod.fst = K.pushforward CutFiber.site := by
  refine Ideal.ext fun S => ⟨?_,?_⟩
  · intro hs
    refine K.subset_small hs fun x h hn => ?_
    exact (x.cut w).ultra.1 (x.law.subset_small hn fun _ _ => h)
  intro hs
  refine K.subset_small hs fun x hx => ?_
  by_contra hn
  exact hx (x.law.subset_small x.law.empty_small fun _ hh => hn hh)

theorem fiberTriangle.mono {L K : Ideal (CutFiber P)} (hl : L.Le K) :
    (fiberTriangle P L).Le (fiberTriangle P K) :=
  fun _ h => hl _ h

end InfinitaryCombinatorics.PCF

/-!
# Both normal projections of one thin relation
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def clubTriangle (P : Point δ → Set (Ideal (Point δ))) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) : Ideal (Point δ × Point δ) :=
  fiberTriangle P (cutFiberIdeal P hd hu)

theorem ClubReservoir.projections (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) :
    (clubTriangle P hd hu).pushforward Prod.fst = pressureIdeal P hd hu ∧
    (clubTriangle P hd hu).pushforward Prod.snd = (pointNS hd hu).localize (· ∈ E) :=
  ⟨(fiberTriangle.fst w.toClubPressure _).trans (cutFiberIdeal.site P hd hu),w.law hd hu⟩

theorem ClubReservoir.normal_marginals (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) :
    IsNormalIdeal ((clubTriangle P hd hu).pushforward Prod.fst) ∧
    IsNormalIdeal ((clubTriangle P hd hu).pushforward Prod.snd) := by
  rw [(w.projections hd hu).1,(w.projections hd hu).2]
  exact ⟨w.normal hd hu,(pointNS_normal hd hu).localize E⟩

theorem ClubReservoir.proper_triangle (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) : (clubTriangle P hd hu).IsProper := by
  have hp := w.proper hd hu
  rw [← (w.projections hd hu).1] at hp
  exact hp

end InfinitaryCombinatorics.PCF

/-!
# Exact prescribed marginals, separately in both directions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubReservoir.source_triangle (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hv : V.IsUltrafilterDual)
    (he : ((pointNS hd hu).localize (· ∈ E)).Le V) :
    ∃ L : Ideal (Point δ × Point δ), L.IsUltrafilterDual ∧ (clubTriangle P hd hu).Le L ∧
      L.pushforward Prod.snd = V ∧ (pressureIdeal P hd hu).Le (L.pushforward Prod.fst) := by
  obtain ⟨K,hK,h,hh,hv'⟩ := w.lift_source hd hu hv he
  refine ⟨_,fiberTriangle.ultra w.toClubPressure hK,fiberTriangle.mono h,hv',?_⟩
  rw [fiberTriangle.fst w.toClubPressure]
  exact hh

theorem ClubReservoir.site_triangle (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hv : U.IsUltrafilterDual)
    (he : (pressureIdeal P hd hu).Le U) :
    ∃ L : Ideal (Point δ × Point δ), L.IsUltrafilterDual ∧ (clubTriangle P hd hu).Le L ∧
      L.pushforward Prod.fst = U ∧ ((pointNS hd hu).localize (· ∈ E)).Le (L.pushforward Prod.snd) := by
  let F (x : CutFiber P) := Ideal.excludePoint x.site
  have hF (x) : (F x).IsUltrafilterDual := Ideal.excludePoint_isUltrafilterDual _
  have hf : (cutFiberIdeal P hd hu).fubini F = pressureIdeal P hd hu := by
    rw [← cutFiberIdeal.site P hd hu]
    refine Ideal.ext fun S => ⟨?_,?_⟩
    · intro h
      exact (cutFiberIdeal P hd hu).subset_small h fun _ hi hn => hn hi
    intro h
    exact (cutFiberIdeal P hd hu).subset_small h fun _ hi => not_not.mp hi
  rw [← hf] at he
  obtain ⟨K,hK,h,hx⟩ := sumDemand.lift hF hv he
  refine ⟨_,fiberTriangle.ultra w.toClubPressure hK,fiberTriangle.mono h,?_,?_⟩
  · rw [fiberTriangle.fst w.toClubPressure,← hx]
    refine Ideal.ext fun S => ⟨?_,?_⟩
    · intro hs
      exact K.subset_small hs fun _ hi => not_not.mp hi
    intro hs
    exact K.subset_small hs fun _ hi hn => hn hi
  rw [← (w.projections hd hu).2]
  exact Ideal.pushforward_mono (fiberTriangle.mono h) _

end InfinitaryCombinatorics.PCF

/-!
# Marginal tail and generator tests against arbitrary cut-dependent assignments
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem clubTriangle.eventually (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    {A : Point δ × Point δ → Prop} (h : ∀ i, ∀ U ∈ P i, U.Eventually fun j => A (i,j)) :
    (clubTriangle P hd hu).Eventually A := by
  change (cutFiberIdeal P hd hu).Eventually fun x =>
    x.law.Eventually fun j => A (x.site,j)
  exact (cutFiberIdeal P hd hu).eventually_of_forall fun x => h x.site x.law x.valid

theorem ClubPressure.triangle_tail (w : ClubPressure E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (g : Point δ → Point δ) :
    (clubTriangle P hd hu).Eventually fun x =>
      x.2 ∈ E ∧ x.2 < x.1 ∧ (g x.1 < x.1 → g x.1 < x.2) := by
  apply clubTriangle.eventually
  intro i U hU
  have v := w.cut i U hU
  by_cases hi : g i < i
  · exact U.eventually_mono (U.eventually_and v.sites (v.finalSeg (g i) hi))
      fun _ hx => ⟨hx.1.1,hx.1.2,fun _ => hx.2⟩
  exact U.eventually_mono v.sites fun _ hx => ⟨hx.1,hx.2,fun h' => (hi h').elim⟩

theorem CutRowData.negative (h : CutRowData k μ G C) (hv : V.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k n) V) (length τ))
    (hm : ν < τ) : V.Eventually fun j => (j,n) ∉ G ν := by
  have hp (x : Point δ × ℕ) := (h.size x.1).trans (base_lt_horizontalRow k x.2 x.1)
  exact ((h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hp hv.1 (fun j => (j,n))).mp ht).2 ν hm

end InfinitaryCombinatorics.PCF

/-!
# Moving-height negatives on one triangular carrier
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem CutRowData.triangle_terminal (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (a : ℕ) (E : Set (Point δ)) (b : Point δ → Cardinal.{u})
    (hb : ∀ i, b i ≤ omegaStep (omegaStep (k i))) :
    (clubTriangle (HighContact k E a) hd h.uncountable).Eventually fun x =>
      (x.2,0) ∉ G (b x.1) := by
  apply clubTriangle.eventually
  rintro i U ⟨hU,_,τ,ht,hg,_⟩
  exact h.negative hU.ultra ht ((hb i).trans_lt hg)

theorem CutRowData.triangle_pure (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (E : Set (Point δ)) (r : Point δ → ℕ)
    (hr : ∀ i, a ≤ r i) (b : Point δ → Cardinal.{u})
    (hb : ∀ i, b i < finStep (omegaStep (k i)) (r i+1)) :
    (clubTriangle (HighContact k E a) hd h.uncountable).Eventually fun x =>
      (x.2,r x.1+1) ∉ G (b x.1) := by
  apply clubTriangle.eventually
  rintro i U ⟨hU,_,τ,_,_,hh⟩
  obtain ⟨ν,_,ht,hg⟩ := hh (r i) (hr i)
  exact h.negative (n := r i+1) hU.ultra ht ((hb i).trans_le hg)

end InfinitaryCombinatorics.PCF

/-!
# Preserving a prescribed proper source law before taking ultrafilters
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem sumDemand.exact {I Z : Type u} {L : Ideal I} {F : I → Ideal Z}
    {V : Ideal Z} (hF : ∀ i, (F i).IsUltrafilterDual)
    (he : (L.fubini F).Le V) : (sumDemand L F V).fubini F = V := by
  refine Ideal.ext fun S => ⟨?_,?_⟩
  · rintro ⟨T,hT,h⟩
    have hx : V.Small fun j => S j ∧ T j := by
      apply he
      refine L.subset_small h fun i hi => ⟨?_,?_⟩
      · exact fun hs => hi ((F i).subset_small hs fun _ hj => hj.1)
      exact ((hF i).small_or_compl_small T).resolve_left
        fun ht => hi ((F i).subset_small ht fun _ hj => hj.2)
    exact V.subset_small (V.union_small hx hT) fun j hj =>
      or_iff_not_imp_right.mpr fun hn => ⟨hj,not_not.mp hn⟩
  intro hS
  refine ⟨fun x => ¬ S x,V.subset_small hS fun _ hi => not_not.mp hi,?_⟩
  exact L.subset_small L.empty_small fun i hi =>
    (hi.1 ((F i).subset_small hi.2 fun _ hx h => h hx)).elim

theorem sumDemand.proper_left {I Z : Type u} {L : Ideal I} {F : I → Ideal Z}
    {V : Ideal Z} (hF : ∀ i, (F i).IsUltrafilterDual)
    (hv : V.IsProper) (he : (L.fubini F).Le V) : (sumDemand L F V).IsProper := by
  rw [← sumDemand.exact hF he] at hv
  exact fun hh => hv ((sumDemand L F V).subset_small hh fun _ _ => trivial)

end InfinitaryCombinatorics.PCF

/-!
# Proper-law lift, with no disintegration assumption
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubReservoir.proper_source (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hv : V.IsProper) (he : ((pointNS hd hu).localize (· ∈ E)).Le V) :
    ∃ K : Ideal (CutFiber P), K.IsProper ∧ (cutFiberIdeal P hd hu).Le K ∧
      (pressureIdeal P hd hu).Le (K.pushforward CutFiber.site) ∧
      K.fubini CutFiber.law = V := by
  rw [← w.law hd hu] at he
  have hz (x : CutFiber P) := (x.cut w.toClubPressure).ultra
  let K := sumDemand (cutFiberIdeal P hd hu) CutFiber.law V
  have h : (cutFiberIdeal P hd hu).Le K := sumDemand.above _ _ _
  exact ⟨K,sumDemand.proper_left hz hv he,h,
    cutFiberIdeal.site P hd hu ▸ Ideal.pushforward_mono h CutFiber.site,sumDemand.exact hz he⟩

theorem ClubReservoir.proper_source_triangle (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hv : V.IsProper) (he : ((pointNS hd hu).localize (· ∈ E)).Le V) :
    ∃ L : Ideal (Point δ × Point δ), L.IsProper ∧ (clubTriangle P hd hu).Le L ∧
      L.pushforward Prod.snd = V ∧ (pressureIdeal P hd hu).Le (L.pushforward Prod.fst) := by
  obtain ⟨K,_,h,hh,hv'⟩ := w.proper_source hd hu hv he
  refine ⟨fiberTriangle P K,?_,fiberTriangle.mono h,hv',?_⟩
  · rw [← hv'] at hv
    exact hv
  rw [fiberTriangle.fst w.toClubPressure]
  exact hh

end InfinitaryCombinatorics.PCF

/-!
# Exact true cofinalities on either projection of the two-coordinate carrier
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubReading.pair (h : ClubReading b) (hu : ℵ₀ < δ)
    {L : Ideal (Point δ × Point δ)} (hl : L.IsProper)
    (π : Point δ × Point δ → Point δ) :
    HasTrueCofinality (frame (b ∘ π) L) (length τ) ↔
      HasTrueCofinality (frame b (L.pushforward π)) (length τ) := by
  obtain ⟨B,hB⟩ := jech_9_5 h.regular h.prog
  have hp (j) : #(Point δ × Point δ) < b j := by
    have eq : #(Point δ × Point δ) = #(Point δ) := by
      simp only [mk_prod,Cardinal.lift_id,Point,mk_ord_toType,mul_eq_self hu.le]
    exact eq.trans_lt (h.prog j)
  exact (hB.readout_iff h.regular h.prog hp hl π).trans
    (hB.readout_iff h.regular h.prog h.prog (hl.pushforward π) id).symm

theorem ClubReservoir.triangle_source_read (w : ClubReservoir E P)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (h : ClubReading b) :
    HasTrueCofinality (frame (b ∘ Prod.snd) (clubTriangle P hd hu)) (length τ) ↔
      HasTrueCofinality (frame b ((pointNS hd hu).localize (· ∈ E))) (length τ) := by
  rw [h.pair hu (w.proper_triangle hd hu),(w.projections hd hu).2]

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous moving obstructions with an arbitrary prescribed original marginal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

/-- All moving tests on one proper two-coordinate law. No intersection
of the tests is taken. The row index can be any function of the cut,
but it cannot also depend on the original coordinate. -/
structure MovingTriangle (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (a : ℕ) (V : Ideal (Point δ)) (L : Ideal (Point δ × Point δ)) : Prop where
  proper : L.IsProper
  source : L.pushforward Prod.snd = V
  tail : ∀ g : Point δ → Point δ,
    L.Eventually fun x => x.2 ∈ E ∧ x.2 < x.1 ∧ (g x.1 < x.1 → g x.1 < x.2)
  terminal : ∀ b : Point δ → Cardinal.{u}, (∀ i, b i ≤ omegaStep (omegaStep (k i))) →
    L.Eventually fun x => (x.2,0) ∉ G (b x.1)
  pure : ∀ r : Point δ → ℕ, (∀ i, a ≤ r i) →
    ∀ b : Point δ → Cardinal.{u}, (∀ i, b i < finStep (omegaStep (k i)) (r i+1)) →
      L.Eventually fun x => (x.2,r x.1+1) ∉ G (b x.1)

theorem MovingTriangle.preserves {L : Ideal (Point δ × Point δ)}
    (w : MovingTriangle k G E a V L) (hu : ℵ₀ < δ) (h : ClubReading b) :
    HasTrueCofinality (frame (b ∘ Prod.snd) L) (length τ) ↔
      HasTrueCofinality (frame b V) (length τ) := by
  rw [h.pair hu w.proper,w.source]

end InfinitaryCombinatorics.PCF

/-!
# Realizing all signed tests on the same law, before or after an ultra extension
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubReservoir.moving (w : ClubReservoir E (HighContact k E a))
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    {L : Ideal (Point δ × Point δ)} (hl : L.IsProper)
    (he : (clubTriangle (HighContact k E a) hd h.uncountable).Le L)
    (hv : L.pushforward Prod.snd = V) : MovingTriangle k G E a V L :=
  ⟨hl,hv,fun g => he _ (w.triangle_tail hd h.uncountable g),
    fun b hb => he _ (h.triangle_terminal hd a E b hb),
    fun r hr b hb => he _ (h.triangle_pure hd E r hr b hb)⟩

theorem ClubReservoir.moving_source (w : ClubReservoir E (HighContact k E a))
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hv : V.IsProper)
    (he : ((pointNS hd h.uncountable).localize (· ∈ E)).Le V) :
    ∃ L, MovingTriangle k G E a V L ∧
      (pressureIdeal (HighContact k E a) hd h.uncountable).Le (L.pushforward Prod.fst) := by
  obtain ⟨L,hl,hs,hv',ht⟩ := w.proper_source_triangle hd h.uncountable hv he
  exact ⟨L,w.moving h hd hl hs hv',ht⟩

theorem ClubReservoir.moving_ultra (w : ClubReservoir E (HighContact k E a))
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hv : V.IsUltrafilterDual)
    (he : ((pointNS hd h.uncountable).localize (· ∈ E)).Le V) :
    ∃ L : Ideal (Point δ × Point δ), L.IsUltrafilterDual ∧ MovingTriangle k G E a V L ∧
      (pressureIdeal (HighContact k E a) hd h.uncountable).Le (L.pushforward Prod.fst) := by
  obtain ⟨L,hl,hs,hv',ht⟩ := w.source_triangle hd h.uncountable hv he
  exact ⟨L,hl,w.moving h hd hl.1 hs hv',ht⟩

end InfinitaryCombinatorics.PCF
