import InfinitaryCombinatorics.PCF.Sh805.PacketGraphClub

/-!
# Pasting height choices without losing the size of any trace

At most κ prescriptions, each on at least κ sites, have disjoint
refinements of size κ. This works at singular κ as well.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {κ : Cardinal.{u}}

/-- Marriage with arbitrarily large reservoirs. No regularity of κ
or disjointness of the reservoirs is needed. -/
theorem full_graph_samples [Nonempty X] (hk : ℵ₀ ≤ κ) (hx : #X ≤ κ)
    (T : X → Set I) (ht : ∀ x, κ ≤ #(T x)) :
    ∃ e : X × Point κ ↪ I, ∀ x i, e (x,i) ∈ T x := by
  classical
  letI : Nonempty (Point κ) :=
    mk_ne_zero_iff.mp (by rw [Point,mk_ord_toType]; exact (aleph0_pos.trans_le hk).ne')
  have hb : #(X × Point κ) ≤ κ := by
    rw [mk_prod,mk_ord_toType]
    simpa only [lift_id] using (mul_le_mul' hx (le_refl κ)).trans_eq (mul_eq_self hk)
  obtain ⟨r⟩ : Nonempty ((X × Point κ) ↪ Point κ) := hb.trans_eq (mk_ord_toType _).symm
  let w (i : Point κ) := (Function.invFun r i).1
  have step (i : Point κ) (v : Iio i → I) : ∃ z ∈ T (w i), z ∉ range v := by
    by_contra! h
    exact (initial_small i).not_ge ((ht _).trans
      ((mk_le_mk_of_subset h).trans mk_range_le))
  choose F hF hne using step
  let W : WellFounded ((· < ·) : Point κ → Point κ → Prop) := wellFounded_lt
  let G (i : Point κ) (v : ∀ j, j < i → I) := F i (fun t => v t.val t.property)
  let d : Point κ → I := W.fix (C := fun _ => I) G
  have eq (i : Point κ) : d i = F i (fun t => d t.val) := W.fix_eq (C := fun _ => I) G i
  have hn {i j} (h : i < j) : d i ≠ d j := by
    intro he
    exact hne j (fun t => d t.val) ⟨⟨i,h⟩,he.trans (eq j)⟩
  have hi : Function.Injective d := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => hn h he.symm) (le_of_not_gt fun h => hn h he)
  refine ⟨r.trans ⟨d,hi⟩,fun x i => ?_⟩
  change d (r (x,i)) ∈ T x
  rw [eq]
  have ha : w (r (x,i)) = x := congrArg Prod.fst
    (Function.leftInverse_invFun r.injective (x,i))
  simpa only [ha] using hF (r (x,i)) (fun t => d t.val)

/-- A single total height graph can agree with every prescription
on a full-size subset of its own set of sites. -/
theorem full_graph_refinement [Nonempty X] (hk : ℵ₀ ≤ κ) (hx : #X ≤ κ)
    (T : X → Set I) (ht : ∀ x, κ ≤ #(T x)) (f : X → I → ℕ) :
    ∃ d : I → ℕ, ∀ x, κ ≤ #{i ∈ T x | d i = f x i} := by
  classical
  letI : Nonempty (Point κ) :=
    mk_ne_zero_iff.mp (by rw [Point,mk_ord_toType]; exact (aleph0_pos.trans_le hk).ne')
  obtain ⟨e,he⟩ := full_graph_samples hk hx T ht
  let d (i) := f (Function.invFun e i).1 i
  refine ⟨d,fun x => ?_⟩
  let r (t : Point κ) : {i ∈ T x | d i = f x i} :=
    ⟨e (x,t),he x t,by simp only [d,Function.leftInverse_invFun e.injective (x,t)]⟩
  have hi : Function.Injective r := by
    intro i j h
    exact congrArg Prod.snd (e.injective (congrArg Subtype.val h))
  exact (mk_ord_toType _).symm.trans_le (mk_le_of_injective hi)

end InfinitaryCombinatorics.PCF

/-!
# Stable traces of the same cardinal size

Minimizing max pcf on all full-size subtraces makes one possible
cofinality persist under every full-size thinning. After the graph
refinement lemma, the resulting labels can therefore be represented
on one graph.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A X : Type u} {κ τ : Cardinal.{u}} {a : A → Cardinal.{u}}
  {d : I → A} {r : I → ℕ → A} {b : X → Cardinal.{u}}

/-- Stability under thinnings of the site set, not of its image.
The map may identify many sites. -/
def FullStableTrace (a : A → Cardinal.{u}) (d : I → A) (κ : Cardinal.{u})
    (T : Set I) (ν : Cardinal.{u}) : Prop :=
  κ ≤ #T ∧ ∀ S ⊆ T, κ ≤ #S → OnSupport a (d '' S) ν

theorem full_stable_trace (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (d : I → A) (hκ : 0 < κ) {T : Set I} (ht : κ ≤ #T) :
    ∃ S ⊆ T, ∃ ν, FullStableTrace a d κ S ν := by
  let P := {ν | ∃ S ⊆ T, κ ≤ #S ∧ OnSupport a (d '' S) ν ∧
    ∀ ρ, OnSupport a (d '' S) ρ → ρ ≤ ν}
  have ex (S : Set I) (hs : κ ≤ #S) :
      ∃ ν, OnSupport a (d '' S) ν ∧ ∀ ρ, OnSupport a (d '' S) ρ → ρ ≤ ν := by
    have hne : S.Nonempty := Set.nonempty_coe_sort.mp (mk_ne_zero_iff.mp (hκ.trans_le hs).ne')
    obtain ⟨ν,hν,hb,_⟩ := support_maximum hr hp (hne.image d)
    exact ⟨ν,hν,hb⟩
  obtain ⟨ν,hν,hb⟩ := ex T ht
  obtain ⟨ρ,⟨S,hS,hs,_,hmax⟩,hmin⟩ :=
    Cardinal.lt_wf.has_min P ⟨ν,T,Subset.rfl,ht,hν,hb⟩
  refine ⟨S,hS,ρ,hs,fun R hR hsize => ?_⟩
  obtain ⟨μ,hμ,hu⟩ := ex R hsize
  have he : μ = ρ := le_antisymm (hmax _ (hμ.mono (image_mono hR)))
    (le_of_not_gt (hmin _ ⟨R,hR.trans hS,hsize,hμ,hu⟩))
  exact he ▸ hμ

/-- Countably many sites are not required. The number of traces can
equal the size of each reservoir. The resulting graph need not use
the original ultrafilter. -/
theorem paste_graph_spectrum {T : Set I} {F : X → Set I} {w : X → I → ℕ}
    (hr : ∀ i, (a i).IsRegular) (hk : ℵ₀ ≤ κ) (hp : ∀ i, κ < a i)
    (hx : #X ≤ κ) (ht : ∀ x, F x ⊆ T)
    (hd : ∀ x, FullStableTrace a (fun i => r i (w x i)) κ (F x) (b x))
    (hl : Possible b τ) :
    ∃ (g : I → ℕ) (S : Set I), S ⊆ T ∧ (∀ i ∈ S, ∃ x, i ∈ F x ∧ g i = w x i) ∧
      OnSupport a ((fun i => r i (g i)) '' S) τ := by
  classical
  obtain ⟨hτ,D,hD,hb⟩ := hl
  have hne : (univ : Set X).Nonempty := by
    by_contra hn
    exact hD.1.not_eventually_false (D.eventually_of_forall (fun x => hn ⟨x,trivial⟩))
  letI : Nonempty X := ⟨hne.choose⟩
  obtain ⟨g,hg⟩ := full_graph_refinement hk hx F (fun x => (hd x).1) w
  let S := {i | ∃ x, i ∈ F x ∧ g i = w x i}
  let Y := (fun i => r i (g i)) '' S
  have ho (x) : OnSupport a Y (b x) := by
    apply ((hd x).2 {i ∈ F x | g i = w x i} (fun _ hi => hi.1) (hg x)).mono
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,⟨x,hi⟩,congrArg (r i) hi.2⟩
  choose V hv he hs using ho
  refine ⟨g,S,?_,fun _ hi => hi,_,hD.fubini V hv,?_,
    fubini_tcf hr (fun i => hx.trans_lt (hp i)) V hv hs hD hb⟩
  · rintro i ⟨x,hx,_⟩
    exact ht x hx
  intro h
  exact hD.1.not_eventually_false (D.eventually_mono h (fun x hh => he x hh))

end InfinitaryCombinatorics.PCF

/-!
# A single graph at a generator limit

Start with any ultrafilter U. A support of minimum size κ lets us
make all selected traces stable under arbitrary κ-sized thinnings.
The graph after pasting realizes the same label, not necessarily
with the initial U. In contrast to a graph sum with prescribed
inner U, the new witness has only one height at each site.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {U : Ideal I} {T : Set I} {τ : Cardinal.{u}}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {H : I → Set ℕ} {r : I → ℕ → A}

/-- Localize to graphs admitting stable spectra on minimum-size
large sets. Individual stable refinements need not be U-large. -/
theorem stable_traces_of_generator_limit (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #A < a i) (hB : JechSystem a B)
    (hk : ℵ₀ ≤ #T) (hp' : ∀ i, #T < a i) (ht : U.Eventually (· ∈ T))
    (hm : ∀ S : Set I, U.Eventually (· ∈ S) → #T ≤ #S)
    (hh : U.Eventually fun i => IsCofinal {n ∈ H i | r i n ∈ B τ})
    (hl : ∀ ν < τ, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ H i → r i n ∉ B ν) :
    ∃ (Y : Type u) (F : Y → Set I) (w : Y → I → ℕ) (b : Y → Cardinal.{u}),
      #Y ≤ #T ∧ (∀ y, F y ⊆ T) ∧ (∀ y, ∀ i ∈ F y, w y i ∈ H i ∧ r i (w y i) ∈ B τ) ∧
      (∀ y, FullStableTrace a (fun i => r i (w y i)) #T (F y) (b y)) ∧
      Possible b τ := by
  classical
  let X := {q : (I → ℕ) × Set I // (q.2 ⊆ T) ∧
    (∀ i ∈ q.2, q.1 i ∈ H i ∧ r i (q.1 i) ∈ B τ) ∧
    ∃ ν, FullStableTrace a (fun i => r i (q.1 i)) #T q.2 ν}
  let L := {S : Set I // U.Eventually (· ∈ S)} × (I → ℕ)
  let l₀ : L := (⟨T,ht⟩,fun _ => 0)
  letI : Nonempty L := ⟨l₀⟩
  let P (l : L) := {x : X | x.val.2 ⊆ l.1.val ∧ ∀ i ∈ x.val.2, l.2 i ≤ x.val.1 i}
  have hn (l) : (P l).Nonempty := by
    let R := {i ∈ T ∩ l.1.val | IsCofinal {n ∈ H i | r i n ∈ B τ}}
    have he : U.Eventually (· ∈ R) := U.eventually_and (U.eventually_and ht l.1.property) hh
    have ex (i : I) : ∃ n : ℕ, i ∈ R → n ∈ H i ∧ r i n ∈ B τ ∧ l.2 i ≤ n := by
      by_cases hi : i ∈ R
      · obtain ⟨n,⟨h₁,h₂⟩,h₃⟩ := hi.2 (l.2 i)
        exact ⟨n,fun _ => ⟨h₁,h₂,h₃⟩⟩
      exact ⟨0,fun h => (hi h).elim⟩
    choose f hf using ex
    obtain ⟨S,hS,ν,hν⟩ := full_stable_trace hr hp (fun i => r i (f i))
      (aleph0_pos.trans_le hk) (hm R he)
    let x : X := ⟨(f,S),fun _ hi => (hS hi).1.1,
      fun i hi => ⟨(hf i (hS hi)).1,(hf i (hS hi)).2.1⟩,ν,hν⟩
    exact ⟨x,fun _ hi => (hS hi).1.2,fun i hi => (hf i (hS hi)).2.2⟩
  have hd (l m : L) : ∃ j, P j ⊆ P l ∩ P m := by
    refine ⟨(⟨l.1.val ∩ m.1.val,U.eventually_and l.1.property m.1.property⟩,l.2 ⊔ m.2),?_⟩
    rintro x ⟨hs,he⟩
    exact ⟨⟨fun _ hi => (hs hi).1,fun i hi => (le_sup_left.trans (he i hi))⟩,
      fun _ hi => (hs hi).2,fun i hi => (le_sup_right.trans (he i hi))⟩
  choose b hb using fun x : X => x.property.2.2
  have ho (x : X) : OnSupport a ((fun i => r i (x.val.1 i)) '' x.val.2) (b x) :=
    (hb x).2 _ Subset.rfl (hb x).1
  have hrb (x : X) : (b x).IsRegular := ((possible_restrict_iff hr _).mpr (ho x)).1
  choose V hv he hs using ho
  have hv' (x : X) := ((hv x).small_or_compl_small _).resolve_left (he x)
  let W := range (fun z : T × ℕ => r z.1.val z.2)
  have hw : #W ≤ #T := by
    apply mk_range_le.trans
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' le_rfl hk).trans_eq (mul_eq_self hk)
  have hW (x : X) : (V x).Eventually (· ∈ W) := by
    apply (V x).eventually_mono (hv' x)
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨(⟨i,x.property.1 hi⟩,x.val.1 i),rfl⟩
  have hE (x : X) : (V x).Eventually (· ∈ (B τ)) := by
    apply (V x).eventually_mono (hv' x)
    rintro _ ⟨i,hi,rfl⟩
    exact (x.property.2.1 i hi).2
  have ha (ν) (hν : ν < τ) : ∃ l, ∀ x ∈ P l, (V x).Small (· ∈ (B ν)) := by
    let Z := {i | ∃ m : ℕ, ∀ n ≥ m, n ∈ H i → r i n ∉ B ν}
    have ex (i : I) : ∃ m : ℕ, i ∈ Z → ∀ n ≥ m, n ∈ H i → r i n ∉ B ν := by
      by_cases hi : i ∈ Z
      · obtain ⟨m,hm⟩ := hi
        exact ⟨m,fun _ => hm⟩
      exact ⟨0,fun h => (hi h).elim⟩
    choose g hg using ex
    refine ⟨(⟨Z,hl ν hν⟩,g),fun x hx => ?_⟩
    apply (V x).subset_small (hv' x)
    rintro _ h ⟨i,hi,rfl⟩
    exact hg i (hx.1 hi) _ (hx.2 i hi) (x.property.2.1 i hi).1 h
  obtain ⟨Y,_,hy,hY⟩ := smallOn_of_generator_limit P hn hd hk hw hr hp' hp hB
    hv hs hW hE ha l₀
  have hpY := (possible_restrict_iff hrb Y).mpr hY
  exact ⟨Y,fun y => y.val.val.2,fun y => y.val.val.1,fun y => b y.val,hy,
    fun y => y.val.property.1,fun y => y.val.property.2.1,fun y => hb y.val,hpY⟩

/-- Combine the stable pieces on one height graph. -/
theorem single_graph_limit (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #A < a i) (hB : JechSystem a B)
    (hk : ℵ₀ ≤ #T) (hp' : ∀ i, #T < a i) (ht : U.Eventually (· ∈ T))
    (hm : ∀ S : Set I, U.Eventually (· ∈ S) → #T ≤ #S)
    (hh : U.Eventually fun i => IsCofinal {n ∈ H i | r i n ∈ B τ})
    (hl : ∀ ν < τ, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ H i → r i n ∉ B ν) :
    ∃ (g : I → ℕ) (S : Set I), S ⊆ T ∧ (∀ i ∈ S, g i ∈ H i ∧ r i (g i) ∈ B τ) ∧
      OnSupport a ((fun i => r i (g i)) '' S) τ := by
  obtain ⟨Y,F,w,b,hy,hF,hw,hb,hpY⟩ :=
    stable_traces_of_generator_limit hr hp hB hk hp' ht hm hh hl
  obtain ⟨g,S,hS,hg,hg'⟩ := paste_graph_spectrum (r := r) (w := w) hr hk hp' hy hF hb hpY
  refine ⟨g,S,hS,fun i hi => ?_,hg'⟩
  obtain ⟨y,hi',e⟩ := hg i hi
  rw [e]
  exact hw y i hi'

end InfinitaryCombinatorics.PCF

/-!
# Retaining the label after changing the ultrafilter

A graph realization need not preserve the initially given horizontal
ultrafilter. Smoothness lets the same new ultrafilter read the label
on every coordinate lying between that graph and the top generator.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {U : Ideal I} {τ : Cardinal.{u}}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {x y : I → A}

/-- Transfer at the *same* horizontal ultrafilter. -/
theorem JechSystem.tcf_sandwich (hB : JechSystem a B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (a ∘ x) U) (length τ))
    (he : U.Eventually fun i => x i ∈ B (a (y i)) ∧ y i ∈ B τ) :
    HasTrueCofinality (frame (a ∘ y) U) (length τ) := by
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (fun i => hr (y i)) hu
  have hg (ρ) := (hB.generates ρ).comap y hr (fun i => hp _)
  have hh (ρ) := (hB.generates ρ).comap x hr (fun i => hp _)
  have hlarge : U.Eventually (· ∈ (y ⁻¹' B ν)) :=
    (hu.small_or_compl_small _).resolve_left
      (ultra_generator (fun i => hr (y i)) (fun i => hp _) (hg _) hu hν)
  have hlo : τ ≤ ν := by
    apply Order.lt_succ_iff.mp
    apply (cofBelow_iff _ ht _).mp
    apply (hh ν).small _ hu
    intro h
    apply hu.not_small_and_compl_small _ ⟨h,?_⟩
    exact U.eventually_mono (U.eventually_and hlarge he)
      fun i hi => hB.transitive _ (y i) hi.1 hi.2.1
  have hup : ν ≤ τ := by
    apply Order.lt_succ_iff.mp
    apply (cofBelow_iff _ hν _).mp
    apply (hg τ).small _ hu
    exact fun h => hu.not_small_and_compl_small _ ⟨h,U.eventually_mono he fun _ hi => hi.2⟩
  exact le_antisymm hup hlo ▸ hν

/-- A prescribed support can be reduced to one of minimum size.
Non-coordinate labels exclude the finite case. -/
theorem least_infinite_support {k : I → Cardinal.{u}} {C : Set I}
    (hr : ∀ i, (k i).IsRegular) (hu : U.IsUltrafilterDual)
    (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame k U) (length τ)) (hn : τ ∉ range k) :
    ∃ T ⊆ C, U.Eventually (· ∈ T) ∧ ℵ₀ ≤ #T ∧ ∀ S : Set I, U.Eventually (· ∈ S) → #T ≤ #S := by
  let P := {ν | ∃ T : Set I, T ⊆ C ∧ U.Eventually (· ∈ T) ∧ #T = ν}
  obtain ⟨_,⟨T,hs,he,rfl⟩,hm⟩ := Cardinal.lt_wf.has_min P ⟨_,C,Subset.rfl,hc,rfl⟩
  refine ⟨T,hs,he,?_,fun S hS => ?_⟩
  · by_contra! h
    letI := lt_aleph0_iff_finite.mp h
    have ho : OnSupport k T τ :=
      ⟨U,hu,fun h' => hu.not_small_and_compl_small _ ⟨h',he⟩,ht⟩
    obtain ⟨z,hz⟩ := (finite_possible_iff _ (fun i : T => hr i.val) _).mp
      ((possible_restrict_iff hr T).mpr ho)
    exact hn ⟨z.val,hz⟩
  exact (le_of_not_gt (hm _ ⟨S ∩ C,inter_subset_right,U.eventually_and hS hc,rfl⟩)).trans
    (mk_le_mk_of_subset inter_subset_left)

end InfinitaryCombinatorics.PCF

/-!
# One height at each original site

The horizontal witness may change, but all three products use the
same new ultrafilter. In particular, this is not merely a graph
contained in the set of pairs with no control of its cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U W : Ideal I}
  {H : I → Set ℕ} {g : I → ℕ}

/-- The original ω+1 column, the selected finite row and its packet
replacement all realize τ at the same W. -/
structure SinglePacketGraph (k : I → Cardinal.{u}) (F : ℕ → Set I) (p : I → ℕ → I)
    (W : Ideal I) (H : I → Set ℕ) (τ : Cardinal.{u}) (g : I → ℕ) : Prop where
  ultra : W.IsUltrafilterDual
  entry : W.Eventually fun i => g i ∈ H i ∧ p i (g i) ∈ F (g i)
  original : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) W) (length τ)
  source : HasTrueCofinality (frame (fun i => finStep (k i) (g i + 1)) W) (length τ)
  replacement : HasTrueCofinality
    (frame (fun i => finStep (k (p i (g i))) (g i + 1)) W) (length τ)

/-- This one graph cannot be bounded in the selected ultrafilter. -/
theorem SinglePacketGraph.diverges (hs : SinglePacketGraph k F p W H τ g)
    (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (m : ℕ) :
    W.Eventually fun i => m ≤ g i := by
  let q (i) := packetCoord p i (g i)
  let T := packetIndex F (Iio m)
  have hfin : T.Finite :=
    (finite_lt_nat m).biUnion (fun n _ => (h.finite n).image (fun j => (j,n+1)))
  have hv := hs.ultra.pushforward q
  have hr := rowArray_regular hk
  have ht : τ.IsRegular := by
    obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed (fun i => hr (q i)) hs.ultra
    exact unique_tcf _ hc hs.replacement ▸ hν
  have hf (z) : #{i // q i = z} < rowArray k z := by
    apply (mk_subtype_le _).trans_lt
    rcases z with ⟨i,_|n⟩
    · exact (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp i).trans (lt_finStep_succ _ n)
  have hc := tcf_pushforward_of_small_fibres q (fun _ => rfl) hr hf hs.ultra.1 ht hs.replacement
  by_contra hn
  have hl : W.Eventually fun i => g i < m :=
    W.subset_small ((hs.ultra.small_or_compl_small _).resolve_right hn)
      fun _ h => le_of_not_gt h
  have he : (W.pushforward q).Eventually (· ∈ T) := W.eventually_mono
    (W.eventually_and hs.entry hl) fun i hi => mem_iUnion₂.mpr ⟨g i,hi.2,_,hi.1.2,rfl⟩
  have ho : OnSupport (rowArray k) T τ :=
    ⟨_,hv,fun h' => hv.not_small_and_compl_small _ ⟨h',he⟩,hc⟩
  letI := hfin.to_subtype
  obtain ⟨⟨z,hz⟩,hz'⟩ := (finite_possible_iff _ (fun z : T => hr z.val) _).mp
    ((possible_restrict_iff hr T).mpr ho)
  obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hz
  exact (h.label n j hj).2.1.ne hz'

/-- Even after a prescribed horizontal localization and arbitrary
site-dependent cofinal thinnings, one graph suffices if the actual
witness can be reselected within that localization. -/
theorem FinitePacketMap.single_graph (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hn : τ ∉ range (fun i => Order.succ (omegaStep (k i))))
    {Z : Set I} (hz : U.Eventually (· ∈ Z)) (hh : U.Eventually fun i => IsCofinal (H i)) :
    ∃ (g : I → ℕ) (W : Ideal I), W.Eventually (· ∈ (C ∩ Z : Set I)) ∧
      SinglePacketGraph k F p W H τ g := by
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
  let J (i) := {n ∈ H i | p i n ∈ F n ∧ z i ∈ B τ ∧
    r i n ∈ B (rowArray k (z i)) ∧ packetCoord p i n ∈ B τ ∧
    r i n ∈ B (rowArray k (packetCoord p i n))}
  have ha : U.Eventually fun i => IsCofinal {n ∈ J i | r i n ∈ B τ} := by
    apply U.eventually_mono (U.eventually_and hh (U.eventually_and hmem he))
    rintro i ⟨hi,hi',m,hm⟩ t
    obtain ⟨l,hl⟩ := omegaStep_tail (hk i) hr hpr (hw i) (r := r i)
      (fun _ => rfl) (hB.generates _)
    obtain ⟨n,hn,htm⟩ := hi (max t (max m l))
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp htm
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
    obtain ⟨h₅,h₆,h₇⟩ := hm n h₃
    exact ⟨n,⟨⟨hn,h₅,hi',hl _ h₄,h₆,h₇⟩,hB.transitive _ _ h₆ h₇⟩,h₁⟩
  have hl (ν) (hv : ν < τ) : U.Eventually fun i =>
      ∃ m : ℕ, ∀ n ≥ m, n ∈ J i → r i n ∉ B ν := by
    apply U.eventually_mono (rowTail_avoids (r := r) hk hp hw hB hu ht
      (U.eventually_of_forall (fun i => ⟨0,fun n _ =>
        (hB.generates _).fiber hr hpr rfl⟩)) hv)
    rintro i ⟨m,hm⟩
    exact ⟨m,fun n hn _ => hm n hn⟩
  obtain ⟨g,S,hS,hg,ho⟩ := single_graph_limit hr hpr hB hkT
    (fun x => (mk_set_le _).trans_lt (hi x)) hlarge hmin ha hl
  let x (i) := r i (g i)
  let y (i) := packetCoord p i (g i)
  obtain ⟨W,hW,hs,hw'⟩ := (onSupport_image_local x hr S
    (fun i _ => (mk_set_le S).trans_lt (hi _))).mp ho
  have hws := (hW.small_or_compl_small _).resolve_left hs
  refine ⟨g,W,W.eventually_mono hws (hS.trans hT),hW,
    W.eventually_mono hws (fun i h' => ⟨(hg i h').1.1,(hg i h').1.2.1⟩),?_,hw',?_⟩
  · exact hB.tcf_sandwich (x := x) (y := z) hr hi hW hw'
      (W.eventually_mono hws fun i h' => ⟨(hg i h').1.2.2.2.1,(hg i h').1.2.2.1⟩)
  exact hB.tcf_sandwich (x := x) (y := y) hr hi hW hw'
    (W.eventually_mono hws fun i h' => (hg i h').1.2.2.2.2.symm)

end InfinitaryCombinatorics.PCF

/-!
# Single height graphs in every neighborhood of a missing label

See Gitik–Schindler–Shelah, Sh:805, Theorem 2.7. No computation of
the tcf at a specified finite-row cut is assumed. This localization
of failure is not the assertion that failure can or cannot occur.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {c : Point δ → Cardinal.{u}}

/-- Given an actual witness, one may insist on any of its large
sets, and on subsequent, independently prescribed cofinal height
traces. The graph witness can be reselected within that large set.
There is no restriction on δ to the first uncountable cardinal. -/
theorem FiniteRowClub.single_graph_of_failure (hf : FiniteRowClub c μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < c i)
    (hg : StrictMono c) (hc : ContinuousBelow c)
    (he : ∀ ξ < μ, ∃ i, ξ < c i)
    (hw : ∀ i, pseudopower (omegaStep (c i)) = Order.succ (omegaStep (c i)))
    (hbad : ¬ OmegaOneClub c μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (c j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (c j))) ∧
      ∃ B F p, JechSystem (rowArray c) B ∧ FinitePacketMap c E τ B F p ∧
        ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually (· ∈ E) →
          HasTrueCofinality (frame (fun j => Order.succ (omegaStep (c j))) U) (length τ) →
          ∀ Z : Set (Point δ), U.Eventually (· ∈ Z) →
          ∀ H : Point δ → Set ℕ, (U.Eventually fun i => IsCofinal (H i)) →
            ∃ (g : Point δ → ℕ) (W : Ideal (Point δ)), W.Eventually (· ∈ (E ∩ Z : Set (Point δ))) ∧
              SinglePacketGraph c F p W H τ g ∧
              ∀ m : ℕ, W.Eventually fun i => m ≤ g i := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,_⟩ :=
    hf.prescribed_packet_of_failure hd hu hk hg hc he hw hbad hA
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,fun U hU hC hτ Z hZ H hH => ?_⟩
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨g,W,hW,hs⟩ := hm.single_graph h0 hp hw hB hU hC hτ hmiss hZ hH
  exact ⟨g,W,hW,hs,hs.diverges hm h0 hp⟩

end InfinitaryCombinatorics.PCF
