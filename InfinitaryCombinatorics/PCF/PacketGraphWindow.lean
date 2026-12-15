import InfinitaryCombinatorics.PCF.PacketGraphSum

/-!
# When can every graph be kept in the same finite windows?

Divergence is modulo the horizontal ultrafilter, and is equivalent
to countable incompleteness. A common bound may vary by site.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {H : I → Set ℕ} {g : I → ℕ} {f : X → I → ℕ} {V : Ideal X} {b : X → Cardinal.{u}}

/-- Countable incompleteness expressed as an unbounded natural. -/
def HasHeightEscape (U : Ideal I) : Prop :=
  ∃ d : I → ℕ, ∀ m : ℕ, U.Eventually fun i => m ≤ d i

theorem HasHeightEscape.bound (h : HasHeightEscape U) (hs : #X ≤ ℵ₀) (f : X → I → ℕ) :
    ∃ G : I → ℕ, ∀ x, U.Eventually fun i => f x i ≤ G i := by
  classical
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨fun _ => 0,fun x => isEmptyElim x⟩
  | inr he =>
    letI := he
    letI := mk_le_aleph0_iff.mp hs
    obtain ⟨d,hd⟩ := h
    obtain ⟨e,he⟩ := exists_surjective_nat X
    choose G hG using fun i => ((finite_le_nat (d i)).image (fun n => f (e n) i)).exists_le
    refine ⟨G,fun x => ?_⟩
    obtain ⟨n,rfl⟩ := he x
    exact U.eventually_mono (hd n) fun i hi => hG i _ ⟨n,hi,rfl⟩

/-- A bounded family of graphs witnessing this packet forces
a divergent natural. No bound independent of the site is possible:
the union of finitely many levels contains only finitely many
coordinates and none has value τ. -/
theorem PacketGraphSum.window_iff (hs : PacketGraphSum k F p U H g τ f V b)
    (h : FinitePacketMap k C τ B F p) (hk : ∀ i, ℵ₀ ≤ k i)
    (hu : U.IsUltrafilterDual) :
    (∃ G : I → ℕ, ∀ x, U.Eventually fun i => f x i ≤ G i) ↔ HasHeightEscape U := by
  refine ⟨?_,fun he => he.bound hs.small f⟩
  rintro ⟨G,hG⟩
  refine ⟨G,fun m => ?_⟩
  by_contra hn
  have hl : U.Eventually fun i => G i < m := by
    have h' := (hu.small_or_compl_small (fun i => m ≤ G i)).resolve_right hn
    exact U.subset_small h' fun i hi => le_of_not_gt hi
  let T := packetIndex F (Iio m)
  have hfin : T.Finite :=
    (finite_lt_nat m).biUnion (fun n _ => (h.finite n).image (fun j => (j,n+1)))
  have hv := heightSum_ultra (r := packetCoord p) (f := f) hu hs.ultra
  have he : (heightSum U (packetCoord p) f V).Eventually T := by
    apply heightSum_eventually.mpr
    apply V.eventually_of_forall
    intro x
    apply U.eventually_mono (U.eventually_and (hs.entry x).2 (U.eventually_and (hG x) hl))
    exact fun i hi => mem_iUnion₂.mpr
      ⟨f x i,hi.2.1.trans_lt hi.2.2,_,hi.1.2,rfl⟩
  have ho : OnSupport (rowArray k) T τ :=
    ⟨_,hv,fun hh => hv.not_small_and_compl_small T ⟨hh,he⟩,hs.total⟩
  letI := hfin.to_subtype
  obtain ⟨⟨z,hz⟩,hz'⟩ := (finite_possible_iff _
    (fun z : T => rowArray_regular hk z.val) _).mp
    ((possible_restrict_iff (rowArray_regular hk) T).mpr ho)
  obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hz
  exact (h.label n j hj).2.1.ne hz'

end InfinitaryCombinatorics.PCF
