import InfinitaryCombinatorics.PCF.OwnerTwin

/-!
# Return every non-principal local reading to the actual inner ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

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

theorem SharedCutWitness.packet_range (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (hy : Z ⊆ Y) (j) : ownerPacket Z q j ⊆ range (x j) := by
  intro l hl
  obtain ⟨s,hs,_,hq,_⟩ := w.trimmed.leaves l (hy hl.1)
  rw [← hl.2,hq]
  exact hs

theorem ownerSpectrum.inner_le (hr : ownerPacket Z q j ⊆ range (x j))
    (hu : U.IsUltrafilterDual) (hs : U.Eventually (ownerPacket Z q j))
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

theorem ownerSpectrum.on_inner (hw : (innerCutLaw x j).Eventually (ownerPacket Z q j))
    (ha : ∀ U : Ideal (Point δ), U.IsUltrafilterDual → (innerCutLaw x j).Le U →
      HasTrueCofinality (frame y U) (length τ)) :
    τ ∈ ownerSpectrum Z q y j := by
  obtain ⟨U,hu,he⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper.pushforward (x j))
  exact ⟨U,hu,fun hh => (hu.small_iff_not_eventually _).mp hh (he _ hw),ha _ hu he⟩

theorem ownerSpectrum.full (hy : ∀ l, (y l).IsRegular)
    (hr : ownerPacket Z q j ⊆ range (x j))
    (hw : (innerCutLaw x j).Eventually (ownerPacket Z q j))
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

end InfinitaryCombinatorics.PCF
