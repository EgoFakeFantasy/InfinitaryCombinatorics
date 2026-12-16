import Mathlib.Data.Fintype.Order
import InfinitaryCombinatorics.PCF.Sh805.CoupledPacketClub
import InfinitaryCombinatorics.PCF.Sh805.SingleGraphClub

/-!
# Interpolating sparse prescribed heights

Fix a cofinal set of allowed heights at each natural rank. Build a
strict interpolation table before choosing the sparse prescriptions.
Only a rank-dependent lower bound and a gap to the next prescribed
rank will be needed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

/-- A diagonal barrier, uniform in all later sparse prescriptions. -/
theorem strict_height_barrier (H : ℕ → Set ℕ) (hh : ∀ i, IsCofinal (H i)) :
    ∃ b : ℕ → ℕ, (∀ i, i < b i) ∧
      ∀ s v : ℕ → ℕ, (∀ i, v i ∈ H (s i)) → (∀ i, b (s i) ≤ v i) →
        (∀ i, v i < s (i+1)) →
        ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ i, g i ∈ H i) ∧ (∀ i, g (s i) = v i) := by
  classical
  choose w hw hl using fun i t : ℕ => hh i (t+1)
  let p (n : ℕ) : ℕ → ℕ := Nat.rec (w 0 n) (fun i a => w (i+1) a)
  have hp (n) : StrictMono (p n) :=
    strictMono_nat_of_lt_succ fun i => hl (i+1) (p n i)
  have hmem (n i) : p n i ∈ H i := by
    cases i with
    | zero => exact hw 0 n
    | succ i => exact hw _ _
  have hgt (n i) : n < p n i :=
    lt_of_lt_of_le (show n < p n 0 from hl 0 n) ((hp n).monotone (Nat.zero_le i))
  refine ⟨fun n => p n n,fun n => hgt n n,fun s v hv hle hgap => ?_⟩
  have hs (i) : s i < v i := lt_of_lt_of_le (hgt (s i) (s i)) (hle i)
  have hmono : StrictMono s := strictMono_nat_of_lt_succ fun i => (hs i).trans (hgap i)
  have hex (j : ℕ) : ∃ i, j ≤ s i := ⟨j,hmono.id_le j⟩
  let r (j : ℕ) := Nat.find (hex j)
  have hr (j) : j ≤ s (r j) := Nat.find_spec (hex j)
  have hmin {j i} (h : j ≤ s i) : r j ≤ i := Nat.find_min' (hex j) h
  have hfix (i) : r (s i) = i := le_antisymm (hmin le_rfl) (hmono.le_iff_le.mp (hr (s i)))
  let g (j : ℕ) := if j = s (r j) then v (r j) else p (s (r j)) j
  have bound (j) : p (s (r j)) j ≤ g j := by
    unfold g
    split
    · next he => simpa only [← he] using (hle (r j))
    exact le_rfl
  refine ⟨g,strictMono_nat_of_lt_succ fun j => ?_,fun j => ?_,fun i => ?_⟩
  · by_cases he : j = s (r j)
    · have hnext : r j + 1 ≤ r (j+1) := Nat.succ_le_of_lt
        (hmono.lt_iff_lt.mp (lt_of_eq_of_lt he.symm (hr (j+1))))
      have h := lt_of_lt_of_le (hgap (r j)) (hmono.monotone hnext)
      have h' := h.trans (hgt _ (j+1))
      exact lt_of_eq_of_lt (if_pos he : g j = v (r j)) (h'.trans_le (bound (j+1)))
    have hr' : r (j+1) = r j := le_antisymm
      (hmin (Nat.succ_le_of_lt ((hr j).lt_of_ne he)))
      (hmin ((Nat.le_succ j).trans (hr (j+1))))
    have h := bound (j+1)
    rw [hr'] at h
    exact lt_of_eq_of_lt (if_neg he : g j = p (s (r j)) j)
      (((hp _ ) (Nat.lt_succ_self j)).trans_le h)
  · unfold g
    split
    · next he => simpa only [← he] using hv (r j)
    exact hmem _ _
  unfold g
  rw [hfix i,if_pos rfl]

end InfinitaryCombinatorics.PCF

/-!
# A strictly increasing refinement of countable prescriptions

Rank the sites injectively by naturals. For each of countably many
infinite sets, require the final graph to copy its prescription on
infinitely many sites. A gap to the next selected rank leaves room
for interpolation through *all* intermediate allowed sets.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

theorem strict_height_refinement {I : Type u}
    (r : I → ℕ) (H : ℕ → Set ℕ) (hh : ∀ i, IsCofinal (H i)) :
    ∃ b : ℕ → ℕ,
      ∀ (X : Type u) [Nonempty X] (F : X → Set I) (w : X → I → ℕ), #X ≤ ℵ₀ →
      (∀ x, ℵ₀ ≤ #(F x)) → (∀ x, Set.InjOn r (F x)) →
      (∀ x, ∀ i ∈ F x, w x i ∈ H (r i) ∧ b (r i) ≤ w x i) →
        ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ i, g i ∈ H i) ∧
          ∀ x, ℵ₀ ≤ #{i ∈ F x | g (r i) = w x i} := by
  classical
  obtain ⟨b,_,hp⟩ := strict_height_barrier H hh
  refine ⟨b,?_⟩
  intro X inst F w hx hf hi hw
  have hcof (x) (m : ℕ) : ∃ i ∈ F x, m ≤ r i := by
    by_contra! h
    apply infinite_coe_iff.mp (aleph0_le_mk_iff.mp (hf x))
    apply Set.Finite.of_finite_image (f := r) _ (hi x)
    apply (finite_lt_nat m).subset
    rintro _ ⟨i,ht,rfl⟩
    exact h i ht
  choose z hz hl using hcof
  letI := mk_le_aleph0_iff.mp hx
  obtain ⟨e,he⟩ := exists_surjective_nat (X × ℕ)
  let d : ℕ → I := Nat.rec (z (e 0).1 (e 0).2)
    (fun t i => z (e (t+1)).1 (max (e (t+1)).2 (w (e t).1 i + 1)))
  let s (t : ℕ) := r (d t)
  let v (t : ℕ) := w (e t).1 (d t)
  have hd (t) : d t ∈ F (e t).1 ∧ (e t).2 ≤ s t := by
    cases t with
    | zero => exact ⟨hz _ _,hl _ _⟩
    | succ t => exact ⟨hz _ _,(le_max_left _ _).trans (hl _ _)⟩
  have hv (t) : v t ∈ H (s t) ∧ b (s t) ≤ v t := hw _ _ (hd t).1
  have hgap (t) : v t < s (t+1) :=
    (le_max_right _ (v t+1)).trans (hl (e (t+1)).1 _)
  obtain ⟨g,hg,hmem,hfix⟩ := hp s v (fun t => (hv t).1) (fun t => (hv t).2) hgap
  refine ⟨g,hg,hmem,fun x => aleph0_le_mk_iff.mpr (infinite_coe_iff.mpr ?_)⟩
  intro hfin
  obtain ⟨m,hm⟩ := (hfin.image r).exists_le
  obtain ⟨t,ht⟩ := he (x,m+1)
  have h := hd t
  have h' : g (r (d t)) = w (e t).1 (d t) := hfix t
  rw [ht] at h h'
  exact not_lt_of_ge (hm _ ⟨d t,⟨h.1,h'⟩,rfl⟩) h.2

end InfinitaryCombinatorics.PCF

/-!
# A single strict graph carrying the original limit label

The admissibility predicates may vary by site. The resulting graph
lies in the original menu at every natural rank, not only on the
support used to witness its cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {U : Ideal I} {T : Set I} {τ : Cardinal.{u}}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {d : I → ℕ} {H : ℕ → Set ℕ} {r : I → ℕ → A} {R : I → ℕ → Prop}

theorem strict_graph_limit (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #A < a i) (hB : JechSystem a B)
    (hk : #T = ℵ₀) (hp' : ∀ i, #T < a i) (ht : U.Eventually (· ∈ T))
    (hm : ∀ S : Set I, U.Eventually (· ∈ S) → #T ≤ #S)
    (hi : Set.InjOn d T) (hc : ∀ i, IsCofinal (H i))
    (hh : U.Eventually fun i => IsCofinal {n ∈ H (d i) | R i n ∧ r i n ∈ B τ})
    (hl : ∀ ν < τ, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, r i n ∉ B ν) :
    ∃ (g : ℕ → ℕ) (S : Set I), StrictMono g ∧ (∀ i, g i ∈ H i) ∧
      S ⊆ T ∧ (∀ i ∈ S, R i (g (d i))) ∧ OnSupport a ((fun i => r i (g (d i))) '' S) τ := by
  classical
  obtain ⟨b,hp₀⟩ := strict_height_refinement d H hc
  let J (i) := {n ∈ H (d i) | b (d i) ≤ n ∧ R i n}
  have ha : U.Eventually fun i => IsCofinal {n ∈ J i | r i n ∈ B τ} := by
    apply U.eventually_mono hh
    intro i he t
    obtain ⟨n,⟨hn,ho,hv⟩,hm⟩ := he (max t (b (d i)))
    exact ⟨n,⟨⟨hn,(le_max_right _ _).trans hm,ho⟩,hv⟩,(le_max_left _ _).trans hm⟩
  have hlow (ν) (hv : ν < τ) : U.Eventually fun i =>
      ∃ m : ℕ, ∀ n ≥ m, n ∈ J i → r i n ∉ B ν := by
    apply U.eventually_mono (hl ν hv)
    rintro i ⟨m,h⟩
    exact ⟨m,fun n hn _ => h n hn⟩
  obtain ⟨X,F,w,c,hx,hF,hw,htc,_,D,hD,hd⟩ :=
    stable_traces_of_generator_limit hr hp hB hk.ge hp' ht hm ha hlow
  have hne : (univ : Set X).Nonempty := by
    by_contra hn
    exact hD.1.not_eventually_false (D.eventually_of_forall (fun x => hn ⟨x,trivial⟩))
  letI : Nonempty X := ⟨hne.choose⟩
  obtain ⟨g,hg,hmem,hbig⟩ := hp₀ X F w (hx.trans_eq hk)
    (fun x => hk.ge.trans (htc x).1) (fun x => hi.mono (hF x))
    (fun x i h => ⟨(hw x i h).1.1,(hw x i h).1.2.1⟩)
  let S := {i | ∃ x, i ∈ F x ∧ g (d i) = w x i}
  let Y := (fun i => r i (g (d i))) '' S
  have ho (x) : OnSupport a Y (c x) := by
    apply ((htc x).2 {i ∈ F x | g (d i) = w x i} (fun _ h => h.1)
      (hk.le.trans (hbig x))).mono
    rintro _ ⟨i,h,rfl⟩
    exact ⟨i,⟨x,h⟩,congrArg (r i) h.2⟩
  choose V hv he hs using ho
  refine ⟨g,S,hg,hmem,?_,?_,_,hD.fubini V hv,?_,
    fubini_tcf hr (fun i => hx.trans_lt (hp' i)) V hv hs hD hd⟩
  · rintro i ⟨x,h,_⟩
    exact hF x h
  · rintro i ⟨x,h,e⟩
    rw [e]
    exact (hw x i h).1.2.2
  intro h
  exact hD.1.not_eventually_false (D.eventually_mono h (fun x hh => he x hh))

end InfinitaryCombinatorics.PCF

/-!
# A strictly increasing single graph on any preassigned site ranking

For a countably supported witness any injection to the natural numbers
can be fixed in advance. This gives strict growth on a ladder in its
original order when the injection is its inverse enumeration. The
admissible height menu is met on every rank, including ranks not used
by the final ultrafilter.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}

theorem FinitePacketMap.strict_graph (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hn : τ ∉ range (fun i => Order.succ (omegaStep (k i))))
    {Z : Set I} (hz : U.Eventually (· ∈ Z)) (d : I → ℕ) (hd : Set.InjOn d Z)
    (H : ℕ → Set ℕ) (hh : ∀ n, IsCofinal (H n)) :
    ∃ (g : ℕ → ℕ) (W : Ideal I), StrictMono g ∧ (∀ n, g n ∈ H n) ∧
      W.Eventually (· ∈ (C ∩ Z : Set I)) ∧ SinglePacketGraph k F p W (H ∘ d) τ (g ∘ d) := by
  classical
  let r (i : I) (n : ℕ) := (i,n+1)
  let z (i : I) := (i,0)
  have hr := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  have hi (x : I × ℕ) : #I < rowArray k x := by
    rcases x with ⟨i,_|n⟩
    · exact (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp i).trans (lt_finStep_succ _ n)
  have he := h.eventually hk hp hB hu hc ht
  have hmem : U.Eventually fun i => z i ∈ B τ :=
    (hu.small_or_compl_small _).resolve_left (ultra_generator
      (a := rowArray k ∘ z) (fun i => hr (z i)) (fun i => hi _)
      ((hB.generates _).comap z hr fun i => hi _) hu ht)
  obtain ⟨T,hT,hlarge,hkT,hmin⟩ := least_infinite_support (C := C ∩ Z)
    (fun i => hr (z i)) hu (U.eventually_and hc hz) ht hn
  let R (i : I) (n : ℕ) : Prop := p i n ∈ F n ∧ z i ∈ B τ ∧
    r i n ∈ B (rowArray k (z i)) ∧ packetCoord p i n ∈ B τ ∧
    r i n ∈ B (rowArray k (packetCoord p i n))
  have ha : U.Eventually fun i => IsCofinal {n ∈ H (d i) | R i n ∧ r i n ∈ B τ} := by
    apply U.eventually_mono (U.eventually_and hmem he)
    rintro i ⟨hi',m,hm⟩ t
    obtain ⟨l,hl⟩ := omegaStep_tail (hk i) hr hpr (hw i) (r := r i)
      (fun _ => rfl) (hB.generates _)
    obtain ⟨n,hn,htm⟩ := hh (d i) (max t (max m l))
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp htm
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
    obtain ⟨h₅,h₆,h₇⟩ := hm n h₃
    exact ⟨n,⟨hn,⟨h₅,hi',hl _ h₄,h₆,h₇⟩,hB.transitive _ _ h₆ h₇⟩,h₁⟩
  have hl (ν) (hv : ν < τ) : U.Eventually fun i =>
      ∃ m : ℕ, ∀ n ≥ m, r i n ∉ B ν :=
    rowTail_avoids (r := r) hk hp hw hB hu ht
      (U.eventually_of_forall (fun i => ⟨0,fun n _ =>
        (hB.generates _).fiber hr hpr rfl⟩)) hv
  have ht' : Set.InjOn d T := hd.mono (hT.trans inter_subset_right)
  have htc : T.Countable := MapsTo.countable_of_injOn (f := d)
    (fun _ _ => mem_univ _) ht' (Set.to_countable _)
  obtain ⟨g,S,hg,hmenu,hS,hpS,ho⟩ := strict_graph_limit (R := R) (r := r) hr hpr hB
    (le_antisymm (le_aleph0_iff_set_countable.mpr htc) hkT)
    (fun x => (mk_set_le _).trans_lt (hi x)) hlarge hmin ht' hh ha hl
  let x (i) := r i (g (d i))
  let y (i) := packetCoord p i (g (d i))
  obtain ⟨W,hW,hs,hw'⟩ := (onSupport_image_local x hr S
    (fun i _ => (mk_set_le S).trans_lt (hi _))).mp ho
  have hws := (hW.small_or_compl_small _).resolve_left hs
  refine ⟨g,W,hg,hmenu,W.eventually_mono hws (hS.trans hT),hW,
    W.eventually_mono hws (fun i h' => ⟨hmenu (d i),(hpS i h').1⟩),?_,hw',?_⟩
  · exact hB.tcf_sandwich (x := x) (y := z) hr hi hW hw'
      (W.eventually_mono hws fun i h' => ⟨(hpS i h').2.2.1,(hpS i h').2.1⟩)
  exact hB.tcf_sandwich (x := x) (y := y) hr hi hW hw'
    (W.eventually_mono hws fun i h' => (hpS i h').2.2.2.symm)

end InfinitaryCombinatorics.PCF

/-!
# Reading sites from heights without losing the chosen label

Unlike a general height graph, a graph injective on one large
support determines a free ultrafilter on heights with a two-way
inverse on large sets. Neither direction uses a new label.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C Z : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {W : Ideal I}
  {H : I → Set ℕ} {h : I → ℕ}

/-- Exact inverse on large sets; the height ultrafilter is literally
the pushforward by the specified height function. -/
theorem SinglePacketGraph.inverse (hg : SinglePacketGraph k F p W H τ h)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hz : W.Eventually (· ∈ Z)) (hi : Set.InjOn h Z) :
    ∃ r : ℕ → I, (W.pushforward h).IsUltrafilterDual ∧
      (∀ m : ℕ, (W.pushforward h).Eventually fun n => m ≤ n) ∧
      (W.pushforward h).pushforward r = W ∧
      (W.Eventually fun i => r (h i) = i) ∧
      (W.pushforward h).Eventually fun n =>
        h (r n) = n ∧ n ∈ H (r n) ∧ p (r n) n ∈ F n := by
  classical
  have hne : Z.Nonempty := by
    by_contra hn
    exact hg.ultra.1.not_eventually_of_forall_not (fun i h => hn ⟨i,h⟩) hz
  letI := hne.to_subtype
  let f : Z → ℕ := fun z => h z.val
  have hf : Function.Injective f := fun i j e =>
    Subtype.ext (hi i.property j.property e)
  let r : ℕ → I := fun n => (Function.invFun f n).val
  have hr : W.Eventually fun i => r (h i) = i :=
    W.eventually_mono hz fun i hx =>
      congrArg Subtype.val (Function.leftInverse_invFun hf ⟨i,hx⟩)
  refine ⟨r,hg.ultra.pushforward h,hg.diverges hm hk hp,?_,hr,?_⟩
  · apply coupling_marginal ((hg.ultra.pushforward h).pushforward r).1 hg.ultra
    intro A ha
    apply W.subset_small (W.union_small ha hr)
    intro i he
    by_cases ht : r (h i) = i
    · exact Or.inl (show A i by simpa only [ht] using he)
    exact Or.inr ht
  apply W.eventually_mono (W.eventually_and hr hg.entry)
  rintro i ⟨e,he⟩
  rw [e]
  exact ⟨rfl,he⟩

/-- On an already specified ladder the ranking can be its original
enumeration. Both site and height laws then come from one free law
on ladder positions. -/
theorem FinitePacketMap.ladder_graph (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hn : τ ∉ range (fun i => Order.succ (omegaStep (k i))))
    (e : ℕ → I) (hi : Function.Injective e) (he : U.Eventually (· ∈ (range e)))
    (L : ℕ → Set ℕ) (hl : ∀ m, IsCofinal (L m)) :
    ∃ (g : ℕ → ℕ) (D : Ideal ℕ), StrictMono g ∧ (∀ n, g n ∈ L n) ∧
      D.IsUltrafilterDual ∧ (∀ m, D.Eventually fun n => m < n) ∧
      (D.Eventually fun n => e n ∈ C) ∧
      SinglePacketGraph k F p (D.pushforward e) (L ∘ Function.invFun e) τ
        (g ∘ Function.invFun e) := by
  classical
  let d := Function.invFun e
  have hd (m) : d (e m) = m := Function.leftInverse_invFun hi m
  have hd' : Set.InjOn d (range e) := by
    rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ eq
    rw [hd,hd] at eq
    exact congrArg e eq
  obtain ⟨g,V,hg,hg',hv,hs⟩ := h.strict_graph hk hp hw hB hu hc ht hn he d hd' L hl
  let D := V.pushforward d
  have he' : V.Eventually fun i => e (d i) = i := by
    apply V.eventually_mono hv
    rintro _ ⟨_,m,rfl⟩
    exact congrArg e (hd m)
  have eq : D.pushforward e = V := by
    apply coupling_marginal ((hs.ultra.pushforward d).pushforward e).1 hs.ultra
    intro A ha
    apply V.subset_small (V.union_small ha he')
    intro i heq
    by_cases ht' : e (d i) = i
    · exact Or.inl (show A i by simpa only [ht'] using heq)
    exact Or.inr ht'
  refine ⟨g,D,hg,hg',hs.ultra.pushforward d,fun m => ?_,?_,?_⟩
  · apply V.eventually_mono (hs.diverges h hk hp (g m+1))
    exact fun i hx => hg.lt_iff_lt.mp (show g m < g (d i) from hx)
  · apply V.eventually_mono (V.eventually_and he' hv)
    rintro i ⟨e',h',_⟩
    rw [e']
    exact h'
  rw [eq]
  exact hs

end InfinitaryCombinatorics.PCF

/-!
# Strict graph interpolations at the first uncountable length

This is still a constraint on failure in Sh:805, Theorem 2.7.
The missing label is preserved, but the site ultrafilter can change.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {c : Point δ → Cardinal.{u}}

/-- The countable carrier can be chosen before the horizontal
witness. The ranking, menu and neighborhood are all arbitrary. -/
theorem FiniteRowClub.strict_graph_of_failure (hf : FiniteRowClub c μ)
    (hδ : δ = Order.succ ℵ₀) (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < c i)
    (hg : StrictMono c) (hc : ContinuousBelow c)
    (he : ∀ ξ < μ, ∃ i, ξ < c i)
    (hw : ∀ i, pseudopower (omegaStep (c i)) = Order.succ (omegaStep (c i)))
    (hbad : ¬ OmegaOneClub c μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (c j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (c j))) ∧
      ∃ B F p, JechSystem (rowArray c) B ∧ FinitePacketMap c E τ B F p ∧
        ∃ T : Set (Point δ), T.Countable ∧
          ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually (· ∈ E) →
            HasTrueCofinality (frame (fun j => Order.succ (omegaStep (c j))) U) (length τ) →
            U.Eventually (· ∈ T) ∧ ∀ Z : Set (Point δ), U.Eventually (· ∈ Z) →
              ∀ d : Point δ → ℕ, Set.InjOn d (Z ∩ T) →
              ∀ H : ℕ → Set ℕ, (∀ n, IsCofinal (H n)) →
                ∃ (g : ℕ → ℕ) (W : Ideal (Point δ)), StrictMono g ∧ (∀ n, g n ∈ H n) ∧
                  W.Eventually (· ∈ (E ∩ (Z ∩ T) : Set (Point δ))) ∧
                  SinglePacketGraph c F p W (H ∘ d) τ (g ∘ d) := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,_⟩ :=
    hf.prescribed_packet_of_failure hd hu hk hg hc he hw hbad hA
  obtain ⟨t,ht'⟩ := he τ ht
  have htc : (Iio t).Countable := le_aleph0_iff_set_countable.mp
    (Order.le_of_lt_succ ((initial_small t).trans_eq hδ))
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,Iio t,htc,fun U hU hC hτ => ?_⟩
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  let z (i : Point δ) := (i,(0 : ℕ))
  have hr := rowArray_regular h0
  have hi (i) : #(Point δ) < rowArray c (z i) :=
    (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
  have hmem : U.Eventually fun i => z i ∈ B τ :=
    (hU.small_or_compl_small _).resolve_left (ultra_generator
      (a := rowArray c ∘ z) (fun i => hr (z i)) hi
      ((hB.generates _).comap z hr hi) hU hτ)
  have hT : U.Eventually (· ∈ (Iio t)) := by
    apply U.eventually_mono hmem
    intro i hi'
    have hle : Order.succ (omegaStep (c i)) ≤ τ := (hB.generates _).le hr hi'
    exact hg.lt_iff_lt.mp (((lt_omegaStep _).trans (Order.lt_succ _)).trans_le hle |>.trans ht')
  exact ⟨hT,fun Z hZ d hi' H hh =>
    hm.strict_graph h0 hp hw hB hU hC hτ hmiss (U.eventually_and hZ hT) d hi' H hh⟩

end InfinitaryCombinatorics.PCF
