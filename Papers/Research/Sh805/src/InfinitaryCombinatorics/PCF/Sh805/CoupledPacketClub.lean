import InfinitaryCombinatorics.PCF.Sh805.PacketSiteClub

/-!
# A coupling criterion for cofinal traces

There is only one ultrafilter on the pairs in each coupling. It has
the two prescribed marginals and lies above every graph from the
first coordinate to the second. This is weaker than requiring the
horizontal Fubini product with the given ultrafilter on the heights.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I} {D : Ideal ℕ} {W : Ideal (I × ℕ)}
  {P : I → ℕ → Prop}

/-- A joint law at arbitrarily late levels, even relative to
the horizontal coordinate. -/
structure SlalomCoupling (U : Ideal I) (D : Ideal ℕ) (W : Ideal (I × ℕ)) : Prop where
  ultra : W.IsUltrafilterDual
  left : W.pushforward Prod.fst = U
  right : W.pushforward Prod.snd = D
  above : ∀ g : I → ℕ, W.Eventually fun z => g z.1 < z.2

/-- A test on a prescribed set of heights is allowed to succeed
at a different set of sites for each such test. -/
def RecurrentAlong (U : Ideal I) (D : Ideal ℕ) (P : I → ℕ → Prop) : Prop :=
  ∀ S : Set ℕ, D.Eventually (· ∈ S) →
    U.Eventually fun i => IsCofinal {n ∈ S | P i n}

theorem SlalomCoupling.slalom (h : SlalomCoupling U D W)
    (he : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, P i n) :
    W.Eventually fun z => P z.1 z.2 := by
  classical
  choose! g hg using fun i (hi : ∃ m : ℕ, ∀ n ≥ m, P i n) => hi
  rw [← h.left] at he
  apply W.eventually_mono (W.eventually_and he (h.above g))
  exact fun z hz => hg _ hz.1 _ hz.2.le

theorem SlalomCoupling.recurrent (h : SlalomCoupling U D W)
    (hp : W.Eventually fun z => P z.1 z.2) : RecurrentAlong U D P := by
  intro S hs
  have hu : U.IsUltrafilterDual := h.left ▸ h.ultra.pushforward Prod.fst
  by_contra hn
  have hb := (hu.small_or_compl_small
    (fun i => IsCofinal {n ∈ S | P i n})).resolve_right hn
  have he : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, ¬ (n ∈ S ∧ P i n) := by
    apply U.subset_small hb
    intro i hi m
    by_contra hc
    exact hi ⟨m,fun n hl hz => hc ⟨n,hz,hl⟩⟩
  have hf := h.slalom (P := fun i n => ¬ (n ∈ S ∧ P i n)) he
  rw [← h.right] at hs
  exact h.ultra.1.not_eventually_of_forall_not (fun _ hx => hx.1 hx.2)
    (W.eventually_and hf (W.eventually_and hs hp))

theorem coupling_marginal {X : Type u} {V J : Ideal X} (hv : V.IsProper)
    (hu : J.IsUltrafilterDual) (hle : J.Le V) : V = J := by
  apply Ideal.ext
  intro P
  refine ⟨fun h => ?_,hle _⟩
  by_contra hn
  have hc := hle _ ((hu.small_or_compl_small P).resolve_left hn)
  exact hv (V.subset_small (V.union_small h hc) fun i _ => Classical.em (P i))

/-- Arbitrary predicate, with no restriction on its vertical
sections: the recurrence criterion is both necessary and sufficient. -/
theorem recurrentAlong_iff (hu : U.IsUltrafilterDual) (hd : D.IsUltrafilterDual) :
    RecurrentAlong U D P ↔
      ∃ W, SlalomCoupling U D W ∧ W.Eventually fun z => P z.1 z.2 := by
  refine ⟨fun h => ?_,fun ⟨_,hw,he⟩ => hw.recurrent he⟩
  let J : Ideal (I × ℕ) := {
    Small := fun A => ∃ S : Set ℕ, D.Eventually (· ∈ S) ∧ U.Eventually fun i =>
      ∃ m : ℕ, ∀ n ≥ m, n ∈ S → P i n → ¬ A (i,n)
    empty_small := ⟨univ,D.eventually_of_forall fun _ => trivial,
      U.eventually_of_forall fun _ => ⟨0,fun _ _ _ _ h => h⟩⟩
    subset_small := by
      rintro A B ⟨S,hs,he⟩ hb
      refine ⟨S,hs,U.eventually_mono he ?_⟩
      rintro i ⟨m,hm⟩
      exact ⟨m,fun n hl hn hp hz => hm n hl hn hp (hb _ hz)⟩
    union_small := by
      rintro A B ⟨S,hs,he⟩ ⟨T,ht,hf⟩
      refine ⟨S ∩ T,D.eventually_and hs ht,U.eventually_mono (U.eventually_and he hf) ?_⟩
      rintro i ⟨⟨m,hm⟩,l,hl⟩
      exact ⟨max m l,fun n hn hu hp hab =>
        hab.elim (hm n ((le_max_left _ _).trans hn) hu.1 hp)
          (hl n ((le_max_right _ _).trans hn) hu.2 hp)⟩ }
  have hj : J.IsProper := by
    rintro ⟨S,hs,he⟩
    apply hu.1.not_eventually_false
    apply U.eventually_mono (U.eventually_and he (h S hs))
    rintro i ⟨⟨m,hm⟩,hi⟩
    obtain ⟨n,⟨hs',hp⟩,hn⟩ := hi m
    exact hm n hn hs' hp trivial
  obtain ⟨W,hw,hle⟩ := exists_ultrafilterDual_ideal_extending _ hj
  have hall : D.Eventually (· ∈ (univ : Set ℕ)) := D.eventually_of_forall fun _ => trivial
  refine ⟨W,⟨hw,coupling_marginal (hw.1.pushforward _) hu ?_,
    coupling_marginal (hw.1.pushforward _) hd ?_,fun g => ?_⟩,?_⟩
  · intro S hs
    have he : U.Eventually fun i => ¬ S i := U.subset_small hs fun _ hi => not_not.mp hi
    exact hle (fun z => S z.1) ⟨univ,hall,U.eventually_mono he fun i hi =>
      ⟨0,fun _ _ _ _ => hi⟩⟩
  · intro S hs
    have he : D.Eventually fun n => ¬ S n := D.subset_small hs fun _ hi => not_not.mp hi
    exact hle (fun z => S z.2) ⟨{n | ¬ S n},he,U.eventually_of_forall fun _ =>
      ⟨0,fun _ _ hn _ => hn⟩⟩
  · exact hle _ ⟨univ,hall,U.eventually_of_forall fun i =>
      ⟨g i + 1,fun _ hn _ _ hh => hh hn⟩⟩
  exact hle _ ⟨univ,hall,U.eventually_of_forall fun _ =>
    ⟨0,fun _ _ _ hp hn => hn hp⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# A graph coupling when the first marginal is countably supported

Disjoint cofinal subtraces can be chosen at countably many sites.
This produces a height ultrafilter, not in general the one specified
in advance. Every original site test is then exactly recoverable
by projection from the heights.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I} {A : Set I} {H : I → Set ℕ}

/-- Assign disjoint witnesses without replacing any of the
prescribed cofinal sets by a common subsequence. -/
theorem countable_site_assignment (ha : A.Countable) (hne : A.Nonempty)
    (hh : ∀ i ∈ A, IsCofinal (H i)) :
    ∃ r : ℕ → I, ∀ i ∈ A, IsCofinal {n ∈ H i | r n = i} := by
  classical
  letI := ha.to_subtype
  letI := hne.to_subtype
  obtain ⟨e,he⟩ := exists_surjective_nat (A × ℕ)
  choose v hv hl using fun (i : A) (m : ℕ) => hh i.val i.property m
  let g : ℕ → ℕ := Nat.rec (v (e 0).1 (e 0).2)
    (fun l a => v (e (l+1)).1 (max (e (l+1)).2 (a+1)))
  have hs : StrictMono g := strictMono_nat_of_lt_succ fun l =>
    (le_max_right _ (g l + 1)).trans (hl (e (l+1)).1 _)
  have hh' (l : ℕ) : g l ∈ H (e l).1.val ∧ (e l).2 ≤ g l := by
    cases l with
    | zero => exact ⟨hv _ _,hl _ _⟩
    | succ l => exact ⟨hv _ _,(le_max_left _ _).trans (hl _ _)⟩
  refine ⟨fun n => (e (Function.invFun g n)).1.val,fun i hi m => ?_⟩
  obtain ⟨l,hl'⟩ := he (⟨i,hi⟩,m)
  have h := hh' l
  rw [hl'] at h
  refine ⟨g l,⟨h.1,?_⟩,h.2⟩
  change (e (Function.invFun g (g l))).1.val = i
  rw [Function.leftInverse_invFun hs.injective l,hl']

/-- A countable large set is enough to produce a graph-supported
coupling within any prescribed trace whose sections are cofinal
at almost all sites. -/
theorem graph_coupling_of_countable (hu : U.IsUltrafilterDual)
    (ha : A.Countable) (he : U.Eventually (· ∈ A))
    (hh : U.Eventually fun i => IsCofinal (H i)) :
    ∃ (D : Ideal ℕ) (W : Ideal (I × ℕ)) (r : ℕ → I),
      SlalomCoupling U D W ∧ W.Eventually (fun z => z.2 ∈ H z.1 ∧ z.1 = r z.2) ∧
      D.pushforward r = U := by
  let T := {i ∈ A | IsCofinal (H i)}
  have ht : U.Eventually (· ∈ T) := U.eventually_and he hh
  have hn : T.Nonempty := by
    by_contra hn
    exact hu.1.not_eventually_of_forall_not (fun i hi => hn ⟨i,hi⟩) ht
  obtain ⟨r,hr⟩ := countable_site_assignment (ha.mono (show T ⊆ A from fun _ h => h.1)) hn
    (H := H) (fun _ h => h.2)
  let K (i : I) := {n ∈ H i | r n = i}
  let f (i : I) (n : ℕ) := (i,n)
  let J := rowTailIdeal U f K
  have hj : J.IsProper := rowTailIdeal_proper hu.1 (U.eventually_mono ht hr)
  obtain ⟨W,hw,hle⟩ := exists_ultrafilterDual_ideal_extending _ hj
  have use {P : I × ℕ → Prop}
      (hp : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ K i → P (i,n)) :
      W.Eventually P := hle _ ((rowTailIdeal_eventually (q := f) (H := K) (P := P)).mpr hp)
  have hleft : W.pushforward Prod.fst = U := by
    apply coupling_marginal (hw.1.pushforward _) hu
    intro S hs
    have h : U.Eventually fun i => ¬ S i := U.subset_small hs fun _ hi => not_not.mp hi
    have h' : W.Eventually (fun z => ¬ S z.1) := use (U.eventually_mono h fun _ hi =>
      ⟨0,fun _ _ _ => hi⟩)
    exact W.subset_small h' fun _ hi hf => hf hi
  have hk : W.Eventually (fun z => z.2 ∈ H z.1 ∧ z.1 = r z.2) :=
    use (U.eventually_of_forall fun _ => ⟨0,fun _ _ hx => ⟨hx.1,hx.2.symm⟩⟩)
  refine ⟨W.pushforward Prod.snd,W,r,⟨hw,hleft,rfl,fun g => ?_⟩,hk,?_⟩
  · exact use (U.eventually_of_forall fun i => ⟨g i + 1,fun _ hn _ => hn⟩)
  apply coupling_marginal ((hw.1.pushforward _).pushforward _) hu
  intro S hs
  rw [← hleft] at hs
  apply W.subset_small (W.union_small hs hk)
  intro z hz
  by_cases heq : z.2 ∈ H z.1 ∧ z.1 = r z.2
  · exact Or.inl (show S z.1 by rw [heq.2]; exact hz)
  exact Or.inr heq

theorem SlalomCoupling.of_graph {D : Ideal ℕ} {W : Ideal (I × ℕ)}
    (h : SlalomCoupling U D W) {r : ℕ → I} (hr : W.Eventually (fun z => z.1 = r z.2)) :
    W = D.pushforward (fun n => (r n,n)) := by
  rw [← h.right]
  apply coupling_marginal h.ultra.1 ((h.ultra.pushforward _).pushforward _)
  intro S hs
  apply W.subset_small (W.union_small hs hr)
  rintro ⟨i,n⟩ hx
  by_cases he : i = r n
  · exact Or.inl (show S (r n,n) by rw [← he]; exact hx)
  exact Or.inr he

theorem countable_of_pushforward_nat {D : Ideal ℕ} {r : ℕ → I}
    (hr : D.pushforward r = U) : ∃ A : Set I, A.Countable ∧ U.Eventually (· ∈ A) := by
  refine ⟨range r,countable_range _,?_⟩
  rw [← hr]
  exact D.eventually_of_forall fun n => mem_range_self n

end InfinitaryCombinatorics.PCF

/-!
# Two products over the same ultrafilter on sites and heights

A scale on the horizontal trace transfers simultaneously to the
original positive rows and to the compressed rows. In particular,
even if the replacements are strictly larger, the two true
cofinalities still coincide for this very coupling.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {D : Ideal ℕ} {W : Ideal (I × ℕ)}

/-- Coordinate pullback after applying a horizontal slalom. The
progressiveness requirement here concerns the possibly repeated
coordinates on the actual domain of the coupling. -/
theorem SlalomCoupling.tcf (h : SlalomCoupling U D W)
    {X : Type u} {a : X → Cardinal.{u}} {r : I → ℕ → X}
    (hr : ∀ x, (a x).IsRegular) (hp : ∀ x, #(I × ℕ) < a x)
    (ht : τ.IsRegular)
    (hs : HasTrueCofinality (frame a (rowTailIdeal U r (fun _ => univ))) (length τ)) :
    HasTrueCofinality (frame (fun z => a (r z.1 z.2)) W) (length τ) := by
  let f : I × ℕ → X := fun z => r z.1 z.2
  let J := rowTailIdeal U r (fun _ => univ)
  have hle : J.Le (W.pushforward f) := by
    intro A ha
    have he : J.Eventually (fun x => ¬ A x) := J.subset_small ha fun _ hx => not_not.mp hx
    have hw : W.Eventually (fun z => ¬ A (f z)) := by
      apply h.slalom (P := fun i n => ¬ A (r i n))
      apply U.eventually_mono (rowTailIdeal_eventually.mp he)
      rintro i ⟨m,hm⟩
      exact ⟨m,fun n hn => hm n hn (mem_univ _)⟩
    exact W.subset_small hw (fun _ hx hh => hh hx)
  obtain ⟨s⟩ := strict_scale_of_tcf hr hs ht
  have hf := tcf_of_scale _ ht ((s.withLargerIdeal _ hle).toScale (h.ultra.1.pushforward f))
  obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed (fun z => hr (f z)) h.ultra
  have hm := tcf_pushforward_of_small_fibres f (fun _ => rfl) hr
    (fun x => (mk_subtype_le (fun z => f z = x)).trans_lt (hp x)) h.ultra.1 hν hc
  have he : ν = τ := unique_tcf _ hm hf
  exact he ▸ hc

/-- Both sequences are read at the same pair of indices in the
original universe. No quotient of one by the other is required. -/
theorem FinitePacketMap.coupled_tcf (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hj : SlalomCoupling U D W) :
    HasTrueCofinality (frame (fun z => finStep (k z.1) (z.2+1)) W) (length τ) ∧
      HasTrueCofinality (frame (fun z => finStep (k (p z.1 z.2)) (z.2+1)) W) (length τ) := by
  have ha := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  let H : I → Set ℕ := fun _ => univ
  have hh : U.Eventually (fun i => IsCofinal (H i)) :=
    U.eventually_of_forall fun _ n => ⟨n,mem_univ _,le_rfl⟩
  obtain ⟨_,_,ht',hs⟩ := h.tcf hk hp hw hB hu hc ht hh
  refine ⟨?_,hj.tcf ha hpr ht' hs⟩
  let r (i : I) (n : ℕ) := (i,n+1)
  have he : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m,
      r i n ∈ B τ ∧ (i,n+1) ∈ B (rowArray k (r i n)) := by
    apply U.eventually_mono (h.eventually hk hp hB hu hc ht)
    rintro i ⟨m,hm⟩
    refine ⟨m,fun n hn => ?_⟩
    obtain ⟨_,h1,h2⟩ := hm n hn
    exact ⟨hB.transitive _ _ h1 h2,(hB.generates _).fiber ha hpr rfl⟩
  have ho := rowTail_tcf hk hp hw hB hu ht he hh
  exact hj.tcf ha hpr ho.1 ho.2

end InfinitaryCombinatorics.PCF

/-!
# Couple a prescribed horizontal witness with a prescribed height law

Each height ultrafilter is chosen *after* the cut. No countable
completeness of the horizontal witness is assumed. The joint witness
need not be a product of its two projections.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {R : Set ℕ} {D : Ideal ℕ} {W : Ideal (I × ℕ)}

theorem RecurrentPacket.along (h : RecurrentPacket k p U R χ)
    (hd : D.IsProper) (he : D.Eventually (· ∈ R)) (htail : ∀ m, D.Eventually fun n => m ≤ n) :
    RecurrentAlong U D fun i n => finStep (k (p i n)) (n+1) < χ := by
  intro S hS
  have hs : IsCofinal (S ∩ R) := by
    intro m
    by_contra hn
    exact hd.not_eventually_of_forall_not (fun n h => hn ⟨n,h⟩)
      (D.eventually_and (D.eventually_and hS he) (htail m))
  apply U.eventually_mono (h.2 _ inter_subset_right hs)
  intro i hi m
  obtain ⟨n,⟨⟨hn,_⟩,hl⟩,hm⟩ := hi m
  exact ⟨n,⟨hn,hl⟩,hm⟩

/-- The replacement coordinates approach the cut from below,
and the two actual (not iterated) products share a tcf. -/
structure CoupledPacket (k : I → Cardinal.{u}) (F : ℕ → Set I) (p : I → ℕ → I)
    (U : Ideal I) (D : Ideal ℕ) (χ τ : Cardinal.{u}) (W : Ideal (I × ℕ)) : Prop
    extends SlalomCoupling U D W where
  entry : W.Eventually fun z => p z.1 z.2 ∈ F z.2
  upper : W.Eventually fun z => finStep (k (p z.1 z.2)) (z.2+1) < χ
  lower : ∀ ξ < χ, W.Eventually fun z => ξ < finStep (k (p z.1 z.2)) (z.2+1)
  source : HasTrueCofinality (frame (fun z => finStep (k z.1) (z.2+1)) W) (length τ)
  target : HasTrueCofinality (frame (fun z => finStep (k (p z.1 z.2)) (z.2+1)) W) (length τ)

theorem UniformPacketCut.coupled (h : UniformPacketCut k p U R χ)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (he : D.Eventually (· ∈ R)) (hj : SlalomCoupling U D W)
    (hl : W.Eventually fun z => finStep (k (p z.1 z.2)) (z.2+1) < χ) :
    CoupledPacket k F p U D χ τ W := by
  obtain ⟨h1,h2⟩ := hm.coupled_tcf hk hp hw hB hu hc ht hj
  refine ⟨hj,?_,hl,fun ξ hξ => ?_,h1,h2⟩
  · apply hj.slalom (P := fun i n => p i n ∈ F n)
    apply U.eventually_mono (hm.eventually hk hp hB hu hc ht)
    rintro i ⟨m,hm'⟩
    exact ⟨m,fun n hn => (hm' n hn).1⟩
  have hlow := hj.slalom (P := fun i n => n ∈ R → ξ < rowArray k (packetCoord p i n))
    (h.2 ξ hξ)
  rw [← hj.right] at he
  exact W.eventually_mono (W.eventually_and hlow he) fun _ hz => hz.1 hz.2

theorem UniformPacketCut.exists_coupled (h : UniformPacketCut k p U R χ)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hd : D.IsUltrafilterDual) (he : D.Eventually (· ∈ R))
    (htail : ∀ m, D.Eventually fun n => m ≤ n) :
    ∃ W, CoupledPacket k F p U D χ τ W := by
  obtain ⟨W,hj,hl⟩ := (recurrentAlong_iff hu hd).mp (h.1.along hd.1 he htail)
  exact ⟨W,h.coupled hm hk hp hw hB hu hc ht he hj hl⟩

variable [LinearOrder I]

/-- In the coupling, neither site is enlarged by changing the height:
the replacement is weakly to the right at the same finite step. -/
theorem CoupledPacket.ordered (h : CoupledPacket k F p U D χ τ W)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (hg : StrictMono k)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    W.Eventually fun z => z.1 ≤ p z.1 z.2 := by
  apply h.toSlalomCoupling.slalom (P := fun i n => i ≤ p i n)
  apply U.eventually_mono (hm.eventually hk hp hB hu hc ht)
  rintro i ⟨m,hm'⟩
  refine ⟨m,fun n hn => ?_⟩
  have ho : OnSupport (rowArray k) (B (rowArray k (packetCoord p i n))) (finStep (k i) (n+1)) :=
    subset_pcfClosure (rowArray_regular hk) _ (hm' n hn).2.2
  have hi : finStep (k i) (n+1) ≤ finStep (k (p i n)) (n+1) :=
    Order.lt_succ_iff.mp ((below_iff_onSupport (rowArray_regular hk)).mp
      (hB.generates _).small _ ho)
  exact hg.le_iff_le.mp ((finStep_strictMono_base _).le_iff_le.mp hi)

end InfinitaryCombinatorics.PCF

/-!
# When a single choice per height suffices

The condition tests every large set of heights before using the
horizontal ultrafilter. A finite union of graphs already suffices,
but a union of finite sections of unbounded size is not substituted.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {R : Set ℕ} {D : Ideal ℕ} {W : Ideal (I × ℕ)}

/-- Projection on one prescribed graph at the same finite height.
The image ideal rather than a relabelling of the cardinal universe
lets the statement cover every universe. -/
theorem CoupledPacket.project (h : CoupledPacket k F p U D χ τ W)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (q : ℕ → I) (he : W.Eventually fun z => p z.1 z.2 = q z.2) :
    D.Eventually (fun n => q n ∈ F n) ∧
    D.Eventually (fun n => finStep (k (q n)) (n+1) < χ) ∧
    (∀ ξ < χ, D.Eventually fun n => ξ < finStep (k (q n)) (n+1)) ∧
    HasTrueCofinality (frame (rowArray k) (D.pushforward fun n => (q n,n+1))) (length τ) := by
  let f (z : I × ℕ) := packetCoord p z.1 z.2
  let g (n : ℕ) := (q n,n+1)
  have hd : W.pushforward f = D.pushforward g := by
    rw [← h.right]
    apply Ideal.ext
    intro A
    exact ⟨fun ha => W.subset_small (W.union_small ha he) (by
      intro z hz
      apply or_iff_not_imp_right.mpr
      intro hn
      change A (p z.1 z.2,z.2+1)
      rw [not_not.mp hn]
      exact hz),fun ha => W.subset_small (W.union_small ha he) (by
      intro z hz
      apply or_iff_not_imp_right.mpr
      intro hn
      change A (q z.2,z.2+1)
      rw [← not_not.mp hn]
      exact hz)⟩
  have transfer (P : I → ℕ → Prop) (hf : W.Eventually fun z => P (p z.1 z.2) z.2) :
      D.Eventually fun n => P (q n) n := by
    rw [← h.right]
    exact W.eventually_mono (W.eventually_and he hf) fun z hz =>
      (show P (q z.2) z.2 from hz.1 ▸ hz.2)
  refine ⟨transfer (fun i n => i ∈ F n) h.entry,
    transfer (fun i n => finStep (k i) (n+1) < χ) h.upper,
    fun ξ hξ => transfer (fun i n => ξ < finStep (k i) (n+1)) (h.lower ξ hξ),?_⟩
  have hr := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  obtain ⟨ν,hν,ht⟩ := ultra_tcf_indexed (fun z => hr (f z)) h.ultra
  have heq : ν = τ := unique_tcf _ ht h.target
  rw [← hd]
  exact tcf_pushforward_of_small_fibres f (fun _ => rfl) hr
    (fun x => (mk_subtype_le (fun z => f z = x)).trans_lt (hpr x)) h.ultra.1 (heq ▸ hν) h.target

/-- Graph selection for some joint witness is exactly recurrence
of a finite union of graphs. All joint data, including the two
true cofinalities, remain attached to the selected witness. -/
theorem UniformPacketCut.selector_iff (h : UniformPacketCut k p U R χ)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hd : D.IsUltrafilterDual) (he : D.Eventually (· ∈ R)) :
    (∃ W, CoupledPacket k F p U D χ τ W ∧
      ∃ q : ℕ → I, W.Eventually fun z => p z.1 z.2 = q z.2) ↔
    ∃ s : Finset (ℕ → I), RecurrentAlong U D fun i n =>
      finStep (k (p i n)) (n+1) < χ ∧ ∃ q ∈ s, p i n = q n := by
  classical
  constructor
  · rintro ⟨W,hj,q,hq⟩
    refine ⟨{q},hj.toSlalomCoupling.recurrent ?_⟩
    exact W.eventually_mono (W.eventually_and hj.upper hq) fun _ hz =>
      ⟨hz.1,q,Finset.mem_singleton_self q,hz.2⟩
  rintro ⟨s,hs⟩
  obtain ⟨W,hj,hz⟩ := (recurrentAlong_iff hu hd).mp hs
  refine ⟨W,h.coupled hm hk hp hw hB hu hc ht he hj (W.eventually_mono hz fun _ hx => hx.1),?_⟩
  by_contra hn
  have hsm := (W.finset_small_iff s (fun q z => p z.1 z.2 = q z.2)).mpr
    (fun q _ => (hj.ultra.small_iff_not_eventually _).mpr fun heq => hn ⟨q,heq⟩)
  exact (hj.ultra.small_iff_not_eventually _).mp hsm
    (W.eventually_mono hz fun _ hx => hx.2)

end InfinitaryCombinatorics.PCF

/-!
# The alternative to a selector over the prescribed height ultrafilter

Failure of a suitable graph forces escape from every prescribed
bounded list on a large set of heights. This is a statement before
choosing any particular coupling.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {R : Set ℕ} {D : Ideal ℕ}

/-- The avoidance is uniform in every fixed finite list. The
cutoff may depend on the horizontal site. -/
def SelectorEscape (k : I → Cardinal.{u}) (p : I → ℕ → I) (U : Ideal I)
    (D : Ideal ℕ) (χ : Cardinal.{u}) : Prop :=
  ∀ s : Finset (ℕ → I), ∃ S : Set ℕ, D.Eventually (· ∈ S) ∧ U.Eventually fun i =>
    ∃ m : ℕ, ∀ n ≥ m, n ∈ S → finStep (k (p i n)) (n+1) < χ →
      ∀ q ∈ s, p i n ≠ q n

theorem selectorEscape_iff (hu : U.IsUltrafilterDual) :
    SelectorEscape k p U D χ ↔ ¬ ∃ s : Finset (ℕ → I),
      RecurrentAlong U D fun i n =>
        finStep (k (p i n)) (n+1) < χ ∧ ∃ q ∈ s, p i n = q n := by
  constructor
  · rintro h ⟨s,hs⟩
    obtain ⟨S,hS,he⟩ := h s
    apply hu.1.not_eventually_false
    apply U.eventually_mono (U.eventually_and he (hs S hS))
    rintro i ⟨⟨m,hm⟩,hi⟩
    obtain ⟨n,⟨hn,hl,q,hq,heq⟩,ht⟩ := hi m
    exact hm _ ht hn hl q hq heq
  intro h s
  have hn : ¬ RecurrentAlong U D (fun i n =>
      finStep (k (p i n)) (n+1) < χ ∧ ∃ q ∈ s, p i n = q n) := fun hf => h ⟨s,hf⟩
  unfold RecurrentAlong at hn
  push Not at hn
  obtain ⟨S,hS,he⟩ := hn
  refine ⟨S,hS,U.subset_small ((hu.small_iff_not_eventually _).mpr he) ?_⟩
  intro i hi m
  by_contra hc
  exact hi ⟨m,fun n hl hn hk q hq heq => hc ⟨n,⟨hn,hk,q,hq,heq⟩,hl⟩⟩

/-- Bounded width on a large set precludes escape. We formulate
the width by an explicit finite list covering the packet there. -/
theorem SelectorEscape.not_covered (h : SelectorEscape k p U D χ)
    {W : Ideal (I × ℕ)} (hj : CoupledPacket k F p U D χ τ W)
    (s : Finset (ℕ → I)) :
    ¬ D.Eventually (fun n => ∀ j ∈ F n, ∃ q ∈ s, j = q n) := by
  intro hs
  apply (selectorEscape_iff (hj.left ▸ hj.ultra.pushforward Prod.fst)).mp h
  refine ⟨s,hj.toSlalomCoupling.recurrent ?_⟩
  rw [← hj.right] at hs
  exact W.eventually_mono (W.eventually_and hj.upper (W.eventually_and hj.entry hs))
    fun z hz => ⟨hz.1,hz.2.2 _ hz.2.1⟩

/-- Either the two prescribed marginal laws allow a genuine
single choice, or every bounded list has a uniform avoidance
witness. The projected product is still read over the original
ultrafilter on heights. -/
theorem UniformPacketCut.project_or_escape (h : UniformPacketCut k p U R χ)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hd : D.IsUltrafilterDual) (he : D.Eventually (· ∈ R)) :
    (∃ W, CoupledPacket k F p U D χ τ W ∧ ∃ q : ℕ → I,
      W.Eventually (fun z => p z.1 z.2 = q z.2) ∧
      D.Eventually (fun n => q n ∈ F n) ∧
      D.Eventually (fun n => finStep (k (q n)) (n+1) < χ) ∧
      (∀ ξ < χ, D.Eventually fun n => ξ < finStep (k (q n)) (n+1)) ∧
      HasTrueCofinality (frame (rowArray k) (D.pushforward fun n => (q n,n+1))) (length τ)) ∨
    SelectorEscape k p U D χ := by
  by_cases ha : SelectorEscape k p U D χ
  · exact Or.inr ha
  obtain ⟨W,hj,q,hq⟩ := (h.selector_iff hm hk hp hw hB hu hc ht hd he).mpr
    (not_not.mp (mt (selectorEscape_iff hu).mpr ha))
  exact Or.inl ⟨W,hj,q,hq,hj.project hk hp q hq⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact graph lifting over every thinning of the chosen heights

For a countably supported horizontal witness there is no need for a
uniform bound on list lengths. We may choose the height ultrafilter
within any common cofinal thinning, obtaining both the original and
the replacement coordinate from a single height.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {R : Set ℕ} {D : Ideal ℕ}

/-- The exact same pair of products as on a coupling, with both
sites obtained deterministically from a single natural number. -/
def GraphPacket (k : I → Cardinal.{u}) (F : ℕ → Set I) (p : I → ℕ → I)
    (U : Ideal I) (D : Ideal ℕ) (χ τ : Cardinal.{u}) (r : ℕ → I) : Prop :=
  D.IsUltrafilterDual ∧ D.pushforward r = U ∧
    CoupledPacket k F p U D χ τ (D.pushforward fun n => (r n,n))

/-- Exact criterion for a height law to be *choosable* in every
thinning, with a deterministic source site. The law may depend on
the thinning, while the packet, the cut and the horizontal witness
are fixed. -/
theorem UniformPacketCut.graph_iff (h : UniformPacketCut k p U R χ)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually (· ∈ C))
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    (∃ A : Set I, A.Countable ∧ U.Eventually (· ∈ A)) ↔
      ∀ S ⊆ R, IsCofinal S → ∃ (D : Ideal ℕ) (r : ℕ → I), D.Eventually (· ∈ S) ∧ GraphPacket k F p U D χ τ r := by
  constructor
  · rintro ⟨A,ha,he⟩ S hs hS
    let H (i : I) := {n ∈ S | rowArray k (packetCoord p i n) < χ}
    obtain ⟨D,W,r,hj,hh,hr⟩ := graph_coupling_of_countable hu ha he (H := H) (h.1.2 S hs hS)
    have hd : D.IsUltrafilterDual := hj.right ▸ hj.ultra.pushforward Prod.snd
    have hs' : D.Eventually (· ∈ S) := by
      rw [← hj.right]
      exact W.eventually_mono hh fun _ hz => hz.1.1
    have heq := hj.of_graph (r := r) (W.eventually_mono hh fun _ hz => hz.2)
    refine ⟨D,r,hs',hd,hr,?_⟩
    rw [← heq]
    exact h.coupled hm hk hp hw hB hu hc ht (D.eventually_mono hs' (fun _ hn => hs hn)) hj
      (W.eventually_mono hh fun _ hz => hz.1.2)
  intro hv
  obtain ⟨_,_,_,_,hr,_⟩ := hv R Subset.rfl h.1.1
  exact countable_of_pushforward_nat hr

/-- In particular the height ultrafilter is free, and the
deterministic replacement really sees the prescribed cofinality. -/
theorem GraphPacket.read {r : ℕ → I} (h : GraphPacket k F p U D χ τ r)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) :
    (∀ g : I → ℕ, D.Eventually fun n => g (r n) < n) ∧
    D.Eventually (fun n => p (r n) n ∈ F n) ∧
    D.Eventually (fun n => finStep (k (p (r n) n)) (n+1) < χ) ∧
    (∀ ξ < χ, D.Eventually fun n => ξ < finStep (k (p (r n) n)) (n+1)) ∧
    HasTrueCofinality (frame (rowArray k)
      (D.pushforward fun n => (p (r n) n,n+1))) (length τ) :=
  ⟨h.2.2.above,h.2.2.project hk hp (fun n => p (r n) n) (D.eventually_of_forall fun _ => rfl)⟩

end InfinitaryCombinatorics.PCF

/-!
# An obstruction involving two prescribed marginals

The height ultrafilter can be prescribed independently after fixing
the recurrent cut. For countable support, including all cuts below
ω₁, it can instead be chosen inside any thinning to get a graph law.
This does not assume the tcf of an arbitrary initial segment.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {b : Point δ → Cardinal.{u}}

/-- The order of choices is club, bad label, finite sets and map;
then arbitrary actual horizontal witness; then cut; then arbitrary
height ultrafilter through the chosen heights. -/
theorem FiniteRowClub.coupling_of_failure (hf : FiniteRowClub b μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < b i)
    (hg : StrictMono b) (hc : ContinuousBelow b)
    (he : ∀ ξ < μ, ∃ i, ξ < b i)
    (hw : ∀ i, pseudopower (omegaStep (b i)) = Order.succ (omegaStep (b i)))
    (hbad : ¬ OmegaOneClub b μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (b j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (b j))) ∧
      ∃ B F p, JechSystem (rowArray b) B ∧ FinitePacketMap b E τ B F p ∧
        ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually (· ∈ E) →
          HasTrueCofinality (frame (fun j => Order.succ (omegaStep (b j))) U) (length τ) →
          ∃ R t, UniformPacketCut b p U R (b t) ∧
            Order.IsSuccLimit t ∧ Order.cof (Iio t) = ℵ₀ ∧ (b t).IsSingular ∧
            b t < τ ∧ τ ≤ pseudopower (b t) ∧ U.Eventually (· ∈ (Iio t)) ∧
            (∀ D : Ideal ℕ, D.IsUltrafilterDual → D.Eventually (· ∈ R) →
              (∀ m, D.Eventually fun n => m ≤ n) →
              ∃ W, CoupledPacket b F p U D (b t) τ W ∧
                W.Eventually (fun z => z.1 ≤ p z.1 z.2 ∧ p z.1 z.2 < t) ∧
                ∀ j < t, W.Eventually fun z => j < p z.1 z.2) ∧
            ((∃ X : Set (Point δ), X.Countable ∧ U.Eventually (· ∈ X)) ↔
              ∀ S ⊆ R, IsCofinal S → ∃ (D : Ideal ℕ) (r : ℕ → Point δ),
                D.Eventually (· ∈ S) ∧ GraphPacket b F p U D (b t) τ r) := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,h⟩ :=
    hf.prescribed_packet_of_failure hd hu hk hg hc he hw hbad hA
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,fun U hU hC hτ => ?_⟩
  obtain ⟨R,t,_,hcut,hlim,hcf,hs,hlt,hpp,hl,hgt,_⟩ := h U hU hC hτ
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  refine ⟨R,t,hcut,hlim,hcf,hs,hlt,hpp,hl,fun D hd' hr htail => ?_,
    hcut.graph_iff hm h0 hp hw hB hU hC hτ⟩
  obtain ⟨W,hj⟩ := hcut.exists_coupled hm h0 hp hw hB hU hC hτ hd' hr htail
  refine ⟨W,hj,W.eventually_and (hj.ordered hm h0 hp hg hB hU hC hτ) ?_,fun j hjt => ?_⟩
  · exact W.eventually_mono hj.upper fun z hz => hg.lt_iff_lt.mp
      ((lt_finStep_succ (b (p z.1 z.2)) _).trans hz)
  have ha := hj.toSlalomCoupling.slalom (P := fun i n => n ∈ R → j < p i n) (hgt j hjt)
  rw [← hj.right] at hr
  exact W.eventually_mono (W.eventually_and ha hr) fun _ hz => hz.1 hz.2

end InfinitaryCombinatorics.PCF
