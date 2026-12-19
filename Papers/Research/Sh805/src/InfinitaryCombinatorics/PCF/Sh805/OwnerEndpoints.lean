import InfinitaryCombinatorics.PCF.Sh805.OwnerLaws

/-!
# Endpoint readings at the owners

Compare original and counterpart columns using the displayed owner laws.
The low factors come from the specified scale cuts.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section OwnerProduct

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R}

theorem SharedCutWitness.fixed_spectrum (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g)
    (hj : J.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le J)
    (hp : ∀ j, (p j).IsRegular)
    (hv : J.Eventually fun j => p j ∈ ownerSpectrum Z q (endpointCofs (g m)) j) :
    HasTrueCofinality (frame p J) (length (finStep (k i) (r m+1))) := by
  have ht : J.Eventually fun j => m ≤ h j :=
    he _ (((Ideal.finiteSet ℕ).pushforward e).eventually_mono ((w.owner_growth v) m)
      fun _ h' => h'.le)
  exact (w.select_spectra v hj he hp (t := fun _ => m) ht hv).mpr
    (.inl ⟨r m,J.eventually_of_forall (fun _ => rfl),rfl⟩)

/-- An overlap on a positive set of owners produces a common
regular selection on an extending ultrafilter. -/
theorem ownerSpectrum.avoid (hy : ∀ l, (y l).IsRegular)
    (hb : ∀ U : Ideal (Point δ), U.IsUltrafilterDual → J.Le U →
      ∀ p : Point δ → Cardinal.{u}, (∀ j, (p j).IsRegular) →
        U.Eventually (fun j => p j ∈ ownerSpectrum Z q y j) →
        U.Eventually (fun j => p j ∈ ownerSpectrum Z q y' j) → False) :
    J.Eventually fun j => Disjoint (ownerSpectrum Z q y j) (ownerSpectrum Z q y' j) := by
  classical
  rw [Ideal.eventually_iff_forall_ultrafilterDual_extension]
  intro U hu he
  rw [show (fun j => Disjoint (ownerSpectrum Z q y j) (ownerSpectrum Z q y' j)) =
      (fun j => ¬∃ τ, τ ∈ ownerSpectrum Z q y j ∧ τ ∈ ownerSpectrum Z q y' j) by
        funext j; simp [Set.disjoint_left]]
  let P (j : Point δ) := ∃ τ, τ ∈ ownerSpectrum Z q y j ∧ τ ∈ ownerSpectrum Z q y' j
  refine (hu.eventually_or_eventually_not P).resolve_left fun hp => ?_
  have ha (j : Point δ) : ∃ τ : Cardinal.{u}, τ.IsRegular ∧
      (P j → τ ∈ ownerSpectrum Z q y j ∧ τ ∈ ownerSpectrum Z q y' j) := by
    by_cases hj : P j
    · obtain ⟨τ,ht,ht'⟩ := hj
      exact ⟨τ,ownerSpectrum.regular hy ht,fun _ => ⟨ht,ht'⟩⟩
    exact ⟨y j,hy j,fun h => (hj h).elim⟩
  choose p hv using ha
  exact hb _ hu he p (fun j => (hv j).1)
    (U.eventually_mono hp fun j hj => ((hv j).2 hj).1)
    (U.eventually_mono hp fun j hj => ((hv j).2 hj).2)

theorem SharedCutWitness.outside_raw (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (hy : Z ⊆ Y) (hk : ∀ j, ℵ₀ ≤ k j)
    (hu : U.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le U)
    (hp : ∀ j, (p j).IsRegular)
    (hv : U.Eventually fun j => p j ∈ ownerSpectrum Z q (horizontalRow k n) j)
    (hN : R ≤ N) :
    ¬HasTrueCofinality (frame p U) (length (finStep (k i) (N+1))) := by
  intro ht
  have hr (l) : (horizontalRow k n l).IsRegular := rowArray_regular hk (l,n)
  obtain ⟨D,hD,hw,hz,ho⟩ := ownerSpectrum.sum hr hp hu.1 hv
  have ha : ((Ideal.finiteSet ℕ).pushforward e).Le ((U.fubini D).pushforward q) := by
    rw [hw.project]
    exact he
  have hf := w.cell_tail hy hz ha
  have hl : CutLaw Y i (U.fubini D) := ⟨hu.fubini D hD,(U.fubini D).eventually_mono hz
    (fun l h' => ⟨hy h',w.below _ (hy h')⟩),hf⟩
  have htrue := (ho _).mp ht
  cases n with
  | succ n => exact w.omitted _ hl n _ hN htrue
  | zero =>
    have hl' : CutLaw X i (U.fubini D) := ⟨hl.ultra,(U.fubini D).eventually_mono hl.sites
      (fun _ h' => ⟨w.trimmed.pool h'.1,h'.2⟩),hf⟩
    obtain ⟨τ,hτ,hh,_⟩ := w.top _ hl'
    exact ((finStep_lt_omegaStep (k i) (N+1)).trans
      ((lt_omegaStep _).trans hh)).ne (unique_tcf _ htrue hτ)

theorem SharedCutWitness.apart (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g) (hm : r m ≠ r n) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
      Disjoint (ownerSpectrum Z q (endpointCofs (g m)) j)
        (ownerSpectrum Z q (endpointCofs (g n)) j) := by
  apply ownerSpectrum.avoid (endpointCofs_regular _)
  intro U hu he p hp h₁ h₂
  have heq := unique_tcf _
    (w.fixed_spectrum v hu.1 he hp h₁) (w.fixed_spectrum v hu.1 he hp h₂)
  exact hm (Nat.succ.inj ((finStep_strictMono _).injective heq))

theorem SharedCutWitness.apart_raw (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g) (hk : ∀ j, ℵ₀ ≤ k j)
    (hm : R ≤ r m) (n : ℕ) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
      Disjoint (ownerSpectrum Z q (endpointCofs (g m)) j)
        (ownerSpectrum Z q (horizontalRow k n) j) := by
  apply ownerSpectrum.avoid (endpointCofs_regular _)
  intro U hu he p hp h₁ h₂
  exact w.outside_raw v.sub hk hu he hp h₂ hm (w.fixed_spectrum v hu.1 he hp h₁)

theorem SharedCutWitness.packet_range (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (hy : Z ⊆ Y) (j) : ownerPacket Z q j ⊆ range (x j) := by
  intro l hl
  obtain ⟨s,hs,_,hq,_⟩ := w.trimmed.leaves l (hy hl.1)
  rw [← hl.2,hq]
  exact hs

theorem ownerSpectrum.inner_le (hr : ownerPacket Z q j ⊆ range (x j))
    (hu : U.IsUltrafilterDual) (hs : U.Eventually (· ∈ ownerPacket Z q j))
    (hn : ∀ l, U ≠ Ideal.excludePoint l) : (innerCutLaw x j).Le U := by
  intro S hS
  have hf : {m | S (x j m)}.Finite := (Ideal.finiteSet_small_iff _).mp hS
  have hi := hf.image (x j)
  have hh := hu.eventually_not_mem_finset_of_forall_ne_excludePoint hn hi.toFinset
  rw [hu.small_iff_not_eventually]
  intro he
  apply hu.1.not_eventually_of_forall_not _ (U.eventually_and hs (U.eventually_and hh he))
  rintro l ⟨hl,h₁,h₂⟩
  apply h₁
  rw [Set.Finite.mem_toFinset]
  obtain ⟨m,hm⟩ := hr hl
  exact ⟨m,show S (x j m) from hm.symm ▸ h₂,hm⟩

theorem ownerSpectrum.on_inner (hw : (innerCutLaw x j).Eventually (· ∈ ownerPacket Z q j))
    (ha : ∀ U : Ideal (Point δ), U.IsUltrafilterDual → (innerCutLaw x j).Le U →
      HasTrueCofinality (frame y U) (length τ)) :
    τ ∈ ownerSpectrum Z q y j := by
  obtain ⟨U,hu,he⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper.pushforward (x j))
  exact ⟨U,hu,fun hh => (hu.small_iff_not_eventually _).mp hh (he _ hw),ha _ hu he⟩

theorem ownerSpectrum.full (hy : ∀ l, (y l).IsRegular)
    (hr : ownerPacket Z q j ⊆ range (x j))
    (hw : (innerCutLaw x j).Eventually (· ∈ ownerPacket Z q j))
    (ha : ∀ U : Ideal (Point δ), U.IsUltrafilterDual → (innerCutLaw x j).Le U →
      HasTrueCofinality (frame y U) (length τ)) :
    ownerSpectrum Z q y j = insert τ (y '' ownerPacket Z q j) := by
  ext ν
  constructor
  · intro hz
    obtain ⟨U,hu,hs,ht⟩ := ownerSpectrum.realize hz
    by_cases hn : ∀ l, U ≠ Ideal.excludePoint l
    · exact Or.inl (unique_tcf _ ht (ha U hu (ownerSpectrum.inner_le hr hu hs hn)))
    push Not at hn
    obtain ⟨l,rfl⟩ := hn
    exact Or.inr ⟨l,(Ideal.excludePoint_eventually_iff _ _).mp hs,
      unique_tcf _ (principal_tcf _ hy l) ht⟩
  rintro (rfl|⟨l,hl,rfl⟩)
  · exact ownerSpectrum.on_inner hw ha
  rw [← hl.2]
  exact ownerSpectrum.leaf hy hl.1

theorem SharedCutWitness.owner_law (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g) (hj : j ∈ range e) :
    (innerCutLaw x j).Eventually (· ∈ ownerPacket Z q j) := by
  let D := innerCutLaw x j
  exact D.eventually_mono (D.eventually_and (v.retain j hj) (w.source.cells j hj))
    fun _ hh => ⟨hh.1,hh.2.1⟩

theorem SharedCutWitness.original_packet (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g) (hk : ∀ j, ℵ₀ ≤ k j) (hj : j ∈ range e)
    (n : ℕ) :
    ownerSpectrum Z q (horizontalRow k n) j =
      insert (L n j) (horizontalRow k n '' ownerPacket Z q j) :=
  ownerSpectrum.full (fun l => rowArray_regular hk (l,n)) (w.packet_range v.sub j)
    (w.owner_law v hj) (fun _ hu he => (w.source.inner j hj).stable _ hu he n)

/-- A cell label is an endpoint of the chosen outer EUB at that
owner, and an actual cofinality of the whole inner profile. -/
structure NativeEndpoint (d : ProfileRequest k e x L c a R)
    (g : Point δ → Ordinal.{u}) (j : Point δ) (τ : Cardinal.{u}) : Prop where
  regular : τ.IsRegular
  earlier : τ < L (d.row+1) j
  persist : ∀ U : Ideal (Point δ), U.IsProper → (innerCutLaw x j).Le U →
    HasTrueCofinality (frame (endpointCofs g) U) (length τ)

def EndpointSource (d : ProfileRequest k e x L c a R) (i : Point δ)
    (q : Point δ → Point δ) (g : Point δ → Ordinal.{u}) (p : Point δ → Cardinal.{u}) : Prop :=
  let J := (Ideal.finiteSet ℕ).pushforward e
  ∃ α ∈ d.cuts, ∃ u : Section (L (d.row+1)),
    SplitCutReadings J (innerCutLaw x) d.inner d.outer d.flat α u g (k i)
      (finStep (k i) (d.rank+1)) ∧
    SplitBoundary J (innerCutLaw x) d.inner u g ∧
    ScaleCut (J.fubini (innerCutLaw x)) (flattenScale q d.inner d.outer) α g ∧
    p = endpointCofs (sectionOrd u) ∧
    J.Eventually fun j => NativeEndpoint d g j (p j)

theorem ProfileRequest.Hit.owner {d₀ : ProfileRequest k e x L c a R}
    {g₀ : Point δ → Ordinal.{u}} (hw : d₀.Hit i q g₀) :
    ∃ p, EndpointSource d₀ i q g₀ p := by
  obtain ⟨α,ha,u,hu,hb,hc,_⟩ := hw
  let J := (Ideal.finiteSet ℕ).pushforward e
  refine ⟨_,α,ha,u,hu,hb,hc,rfl,?_⟩
  apply J.eventually_mono (J.eventually_and hu.actual hu.inner)
  intro j hj
  exact ⟨endpointCofs_regular _ _,hj.1.1.trans_lt hj.1.2,
    fun _ hp he => (hj.2 _ hp he).2⟩

theorem SharedCutWitness.profile_packet (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h r g)
    {d₀ : ProfileRequest k e x L c a R} (hs : EndpointSource d₀ i q (g m) p) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
      NativeEndpoint d₀ (g m) j (p j) ∧
      ownerSpectrum Z q (endpointCofs (g m)) j =
        insert (p j) (endpointCofs (g m) '' ownerPacket Z q j) := by
  obtain ⟨_,_,_,_,_,_,_,ha⟩ := hs
  let J := (Ideal.finiteSet ℕ).pushforward e
  have hj : J.Eventually (· ∈ range e) :=
    (Ideal.finiteSet ℕ).eventually_of_forall fun m => mem_range_self m
  refine J.eventually_mono (J.eventually_and hj ha) fun j hh =>
    ⟨hh.2,ownerSpectrum.full (endpointCofs_regular _) (w.packet_range v.sub j)
      (w.owner_law v hh.1) (fun _ hu he => hh.2.persist _ hu.1 he)⟩

end OwnerProduct

end InfinitaryCombinatorics.PCF
