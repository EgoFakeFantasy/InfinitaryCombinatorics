import InfinitaryCombinatorics.PCF.Sh805.LowCutOuter

/-!
# One club closes under earlier witnesses of every finite prefix of tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

/-- At station i, a source l < i with the first N tests at i
has an intermediate witness j from the original stationary family.
The test at l may depend on j. No stationary intersection is taken. -/
def MarginReturns (T : Set (Point δ)) (P : ℕ → Point δ → Point δ → Prop)
    (i : Point δ) : Prop :=
  ∀ n, ∀ l < i, (∀ m ≤ n, P m i l) →
    ∃ j ∈ T, l < j ∧ j < i ∧ ∀ m ≤ n, P m j l

theorem margin_returns_club (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (T : Set (Point δ)) (P : ℕ → Point δ → Point δ → Prop) :
    ∃ D, IsClub D ∧ ∀ i ∈ T ∩ D, MarginReturns T P i := by
  classical
  let W (n : ℕ) (l j : Point δ) := j ∈ T ∧ l < j ∧ ∀ m ≤ n, P m j l
  have step (n : ℕ) (l : Point δ) : ∃ j, (∃ t, W n l t) → W n l j := by
    by_cases h : ∃ t, W n l t
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨l,fun h' => (h h').elim⟩
  choose w hw using step
  choose D hD hcl using fun n => club_closed_below hd hu (w n)
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  refine ⟨⋂ n, D n,IsClub.iInter (hco.trans_ne hu.ne') hω hD,?_⟩
  intro i hi n l hl hp
  have h := hw n l ⟨i,hi.1,hl,hp⟩
  exact ⟨w n l,h.1,h.2.1,hcl n i (mem_iInter.mp hi.2 n) l hl,h.2.2⟩

end InfinitaryCombinatorics.PCF

/-!
# Interleave the original witnesses with returned owners on one strict ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

/-- Owners interlace a subsequence of the original source points.
Their first n requirements are paid by that very source. -/
structure MarginPairs (T : Set (Point δ)) (P : ℕ → Point δ → Point δ → Prop)
    (i : Point δ) (f e q : ℕ → Point δ) : Prop where
  original : ∀ m, q m ∈ range f
  owners : ∀ m, e m ∈ T
  bounded : ∀ m, e m < i
  lower : ∀ m, q m < e m
  upper : ∀ m, e m < q (m+1)
  hit : ∀ m, ∀ n ≤ m, P n (e m) (q m)

theorem MarginReturns.pairs (h : MarginReturns T P i)
    (he : ∀ m, f m < i)
    (ht : ∀ l < i, K.Eventually fun j => l < j)
    (hr : K.Eventually (· ∈ (range f))) (hk : K.IsProper)
    (hp : ∀ n, K.Eventually (P n i)) :
    ∃ e y, MarginPairs T P i f e y := by
  have joint (n : ℕ) : K.Eventually fun l => ∀ m ≤ n, P m i l := by
    induction n with
    | zero =>
      exact K.eventually_mono (hp 0) fun _ h m hm => (Nat.eq_zero_of_le_zero hm).symm ▸ h
    | succ n ih =>
      refine K.eventually_mono (K.eventually_and ih (hp (n+1))) ?_
      intro l hl m hm
      rcases hm.eq_or_lt with rfl|hm
      · exact hl.2
      exact hl.1 m (Nat.le_of_lt_succ hm)
  let L := Iio i
  have step (n : ℕ) (b : L) : ∃ p : Point δ × L, p.1 ∈ range f ∧ b.val < p.1 ∧
      p.2.val ∈ T ∧ p.1 < p.2.val ∧ ∀ m ≤ n, P m p.2.val p.1 := by
    have hl : ∃ l, l ∈ range f ∧ b.val < l ∧ ∀ m ≤ n, P m i l := by
      by_contra! hn
      apply hk.not_eventually_false
      refine K.eventually_mono (K.eventually_and hr (K.eventually_and
        (ht _ b.property) (joint n))) ?_
      intro l hl
      obtain ⟨m,hm,hh⟩ := hn l hl.1 hl.2.1
      exact hh (hl.2.2 m hm)
    obtain ⟨l,hf,hl,hm⟩ := hl
    have hi : l < i := by
      obtain ⟨k,rfl⟩ := hf
      exact he k
    obtain ⟨j,hj,h',hj',hd⟩ := h n l hi hm
    exact ⟨⟨l,⟨j,hj'⟩⟩,hf,hl,hj,h',hd⟩
  choose w hw using step
  let p : ℕ → Point δ × L := Nat.rec (w 0 ⟨f 0,he 0⟩) (fun m p => w (m+1) p.2)
  have hp (m) : (p m).1 ∈ range f ∧ (p m).2.val ∈ T ∧
      (p m).1 < (p m).2.val ∧ ∀ n ≤ m, P n (p m).2.val (p m).1 := by
    have hx : ∃ b, p m = w m b := by
      cases m with
      | zero => exact ⟨⟨f 0,he 0⟩,rfl⟩
      | succ n => exact ⟨(p n).2,rfl⟩
    obtain ⟨b,hb⟩ := hx
    rw [hb]
    exact ⟨(hw m b).1,(hw m b).2.2⟩
  exact ⟨fun m => (p m).2.val,fun m => (p m).1,fun m => (hp m).1,
    fun m => (hp m).2.1,fun m => (p m).2.property,fun m => (hp m).2.2.1,
    fun m => (hw (m+1) (p m).2).2.1,fun m => (hp m).2.2.2⟩

end InfinitaryCombinatorics.PCF

/-!
# Literal pushback to the original finite-exception ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

variable {y : ℕ → Point δ}

theorem MarginPairs.increasing (p : MarginPairs T P i f e y) : StrictMono e :=
  strictMono_nat_of_lt_succ fun m => (p.upper m).trans (p.lower (m+1))

theorem MarginPairs.pull (p : MarginPairs T P i f e y) :
    ∃ q : Point δ → Point δ, (∀ m, q (e m) = y m) ∧
      ((Ideal.finiteSet ℕ).pushforward f).Le
        (((Ideal.finiteSet ℕ).pushforward e).pushforward q) ∧
      ∀ n, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => P n j (q j) := by
  let q := y ∘ Function.invFun e
  have hq (m) : q (e m) = y m := by
    simp only [q,Function.comp,Function.leftInverse_invFun p.increasing.injective m]
  refine ⟨q,hq,?_,?_⟩
  · have hs : StrictMono y :=
      strictMono_nat_of_lt_succ fun m => (p.lower m).trans (p.upper m)
    intro A hA
    change {m | A (f m)}.Finite at hA
    change {m | A (q (e m))}.Finite
    refine ((hA.image f).preimage hs.injective.injOn).subset ?_
    intro m hm
    change A (q (e m)) at hm
    rw [hq] at hm
    obtain ⟨l,hl⟩ := p.original m
    exact ⟨l,show A (f l) from hl.symm ▸ hm,hl⟩
  intro n
  change {m | ¬ P n (e m) (q (e m))}.Finite
  apply (finite_lt_nat n).subset
  intro m hm
  exact lt_of_not_ge fun h => hm ((hq m).symm ▸ p.hit m n h)

theorem MarginPairs.tails (p : MarginPairs T P i f e y)
    (hf : ∀ l < i, ((Ideal.finiteSet ℕ).pushforward f).Eventually fun j => l < j) :
    ∀ l < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => l < j := by
  obtain ⟨q,hq,hp,_⟩ := p.pull
  intro l hl
  have h : (Ideal.finiteSet ℕ).Eventually fun m => l < q (e m) := hp _ (hf l hl)
  exact (Ideal.finiteSet ℕ).eventually_mono h fun m hm =>
    (hm.trans_eq (hq m)).trans (p.lower m)

end InfinitaryCombinatorics.PCF

/-!
# Same-law lower transfer over two fixed coordinate selectors
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

/-- The first product is on the literal pushed law. Neither map
is required to be injective. -/
theorem JechSystem.margin_le {I X Z : Type u}
    {a : Z → Cardinal.{u}} {G : Cardinal.{u} → Set Z}
    {U : Ideal I} {f : X → Z} {g : I → Z} {q : I → X}
    (h : JechSystem a G) (hr : ∀ z, (a z).IsRegular)
    (hi : ∀ z, #I < a z) (hx : ∀ z, #X < a z)
    (hu : U.IsUltrafilterDual)
    (hp : U.Eventually fun i => f (q i) ∈ G (a (g i)))
    (hf : HasTrueCofinality (frame (a ∘ f) (U.pushforward q)) (length ν))
    (hg : HasTrueCofinality (frame (a ∘ g) U) (length τ)) : ν ≤ τ := by
  have ht : U.Eventually (· ∈ (g ⁻¹' G τ)) :=
    (hu.small_or_compl_small _).resolve_left
      (ultra_generator (fun i => hr (g i)) (fun i => hi _)
        ((h.generates τ).comap g hr (fun _ => hi _)) hu hg)
  apply Order.lt_succ_iff.mp
  apply (cofBelow_iff _ hf _).mp
  apply ((h.generates τ).comap f hr (fun _ => hx _)).small _ (hu.pushforward q)
  intro he
  exact (hu.pushforward q).not_small_and_compl_small _ ⟨he,U.eventually_mono
    (U.eventually_and ht hp) fun i hh => h.transitive _ (g i) hh.1 hh.2⟩

end InfinitaryCombinatorics.PCF

/-!
# Source sites, indexed readings and the common returned margin
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

/-- Independent of the arithmetic of the input rows. The lengths
need not be coordinates of the input, or lie below its supremum. -/
structure MarginInput (T : Set (Point δ)) (A B : Point δ → ℕ → Cardinal.{u})
    (x : Point δ → ℕ → Point δ) : Prop where
  factors : ∀ j n, (A j n).IsRegular ∧ δ < A j n
  labels : ∀ j n, (B j n).IsRegular ∧ δ < B j n
  below : ∀ i ∈ T, ∀ m, x i m < i
  reaches : ∀ i ∈ T, ∀ l < i, (innerCutLaw x i).Eventually fun j => l < j
  reads : ∀ i ∈ T, ∀ K : Ideal (Point δ), K.IsUltrafilterDual → (innerCutLaw x i).Le K →
    ∀ n, HasTrueCofinality (frame (fun j => A j n) K) (length (B i n))

/-- Owners are chosen just once. All orders, including all countably
many coordinates, are then tested at that same sequence of owners. -/
structure ReturnedMargins (T : Set (Point δ)) (B : Point δ → ℕ → Cardinal.{u})
    (i : Point δ) (e : ℕ → Point δ) : Prop where
  increasing : StrictMono e
  sites : ∀ m, e m ∈ T ∩ Iio i
  tails : ∀ l < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => l < j
  lower : ∀ K : Ideal (Point δ), K.IsUltrafilterDual →
    ((Ideal.finiteSet ℕ).pushforward e).Le K → ∀ n τ,
    HasTrueCofinality (frame (fun j => B j n) K) (length τ) → B i n ≤ τ

end InfinitaryCombinatorics.PCF

/-!
# One progressive array of the original factors and the actual inner lengths
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

abbrev MarginIndex (δ : Cardinal.{u}) := (Point δ × ℕ) ⊕ (Point δ × ℕ)

def marginArray (A B : Point δ → ℕ → Cardinal.{u}) : MarginIndex δ → Cardinal.{u} :=
  Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2)

theorem MarginInput.reg (h : MarginInput T A B x) (z : MarginIndex δ) :
    (marginArray A B z).IsRegular ∧ δ < marginArray A B z := by
  cases z with
  | inl p => exact h.factors p.1 p.2
  | inr p => exact h.labels p.1 p.2

theorem MarginInput.progressive (h : MarginInput T A B x)
    (hu : ℵ₀ < δ) (z : MarginIndex δ) : #(MarginIndex δ) < marginArray A B z := by
  have hs : #(Point δ × ℕ) ≤ δ := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' (mk_ord_toType δ).le hu.le).trans_eq (mul_eq_self hu.le)
  have hc : #(MarginIndex δ) ≤ δ := by
    simp only [MarginIndex,mk_sum,lift_id]
    exact (add_le_add hs hs).trans_eq (add_eq_self hu.le)
  exact hc.trans_lt (h.reg z).2

def marginTest (B : Point δ → ℕ → Cardinal.{u})
    (G : Cardinal.{u} → Set (MarginIndex δ)) (n : ℕ) (i l : Point δ) : Prop :=
  Sum.inl (l,n) ∈ G (B i n)

end InfinitaryCombinatorics.PCF

/-!
# Preserve every inner row lower bound for every extension of the new owner ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

variable {G : Cardinal.{u} → Set (MarginIndex δ)}

theorem MarginInput.test (h : MarginInput T A B x)
    (hG : JechSystem (marginArray A B) G) (hi : i ∈ T)
    (hk : K.IsUltrafilterDual) (he : (innerCutLaw x i).Le K) (n : ℕ) :
    K.Eventually (marginTest B G n i) := by
  let u : Point δ → MarginIndex δ := fun l => Sum.inl (l,n)
  have hm (z) := (mk_ord_toType δ).trans_lt (h.reg z).2
  have ht : HasTrueCofinality (frame (marginArray A B ∘ u) K) (length (B i n)) :=
    h.reads i hi K hk he n
  exact (hk.small_or_compl_small (· ∈ (u ⁻¹' G (B i n)))).resolve_left
    (ultra_generator (fun l => (h.reg (u l)).1) (fun l => hm (u l))
      ((hG.generates _).comap u (fun z => (h.reg z).1) (fun _ => hm _)) hk ht)

theorem MarginInput.reflect (h : MarginInput T A B x)
    (hG : JechSystem (marginArray A B) G) (hi : i ∈ T)
    (hc : MarginReturns T (marginTest B G) i) :
    ∃ e, ReturnedMargins T B i e := by
  obtain ⟨L,hL,hf⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper (I := ℕ) |>.pushforward (x i))
  obtain ⟨e,y,p⟩ := hc.pairs (h.below i hi)
    (fun l hl => hf _ (h.reaches i hi l hl))
    (hf _ ((Ideal.finiteSet ℕ).eventually_of_forall (fun m => mem_range_self m)))
    hL.1 (h.test hG hi hL hf)
  obtain ⟨q,_,hq,hp⟩ := p.pull
  refine ⟨e,p.increasing,fun m => ⟨p.owners m,p.bounded m⟩,p.tails (h.reaches i hi),?_⟩
  intro K hk he n τ ht
  have hf' : (innerCutLaw x i).Le (K.pushforward q) :=
    fun Z hz => Ideal.pushforward_mono he q Z (hq _ hz)
  have hm (z) := (mk_ord_toType δ).trans_lt (h.reg z).2
  exact hG.margin_le (f := fun l => Sum.inl (l,n)) (g := fun j => Sum.inr (j,n))
    (q := q) (fun z => (h.reg z).1) hm hm hk (he _ (hp n))
    (h.reads i hi _ (hk.pushforward q) hf' n) ht

end InfinitaryCombinatorics.PCF

/-!
# A simultaneous recurrence theorem for true inner readings
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

/-- The input may have arbitrarily many stations. Each selected owner
ladder works uniformly for all rows and all of its tail ultrafilters,
including those chosen only after seeing the entire ladder. -/
theorem MarginInput.recurrent (h : MarginInput T A B x) (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ D, IsClub D ∧ ∀ i ∈ T ∩ D, ∃ e, ReturnedMargins T B i e := by
  obtain ⟨G,hG⟩ := jech_9_5 (fun z => (h.reg z).1) (h.progressive hu)
  obtain ⟨D,hD,hc⟩ := margin_returns_club hd hu T (marginTest B G)
  exact ⟨D,hD,fun i hi => h.reflect hG hi.1 (hc i hi)⟩

theorem MarginInput.stationary (h : MarginInput T A B x) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (ht : PcfProject.Stationary T) :
    PcfProject.Stationary {i ∈ T | ∃ e, ReturnedMargins T B i e} := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨D,hD,hc⟩ := h.recurrent hd hu
  refine PcfProject.stationary_mono ?_
    (stationary_inter_isClub (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu) ht hD)
  exact fun i hi => ⟨hi.1,hc i hi⟩

end InfinitaryCombinatorics.PCF
