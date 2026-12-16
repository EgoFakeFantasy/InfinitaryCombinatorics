import InfinitaryCombinatorics.PCF.SpectralTestPasting
import InfinitaryCombinatorics.PCF.SpectralDiagonalLimit

/-!
# The two complementary tables on a cut

One family generates at *all* labels and is tested only by a short
outer list; the other is tested at *all* thresholds and only has to
generate at the prescribed inner labels and below the cut. Neither
family is required to extend the other.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {S : Set I} {κ : Cardinal.{u}}
    {Λ : Set Cardinal.{u}}

/-- Any list of unsplit tests with a short code over a good prefix. -/
theorem HasSpectralSystem.outer_table (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : HasSpectralSystem (fun i : S => a i.val))
    (hw : ℵ₁ ≤ κ) (hi : #I ≤ κ) (ha : ∀ i ∉ S, Order.succ κ < a i)
    (hl : #Λ ≤ lift.{u+1} κ) {T : Cardinal.{u} → Set I}
    (ht : ∀ ν ∈ Λ, UnsplitSpectrum a (T ν)) :
    ∃ C : Cardinal.{u} → Set I, (∀ ν, Generates a ν (C ν)) ∧
      ∀ ν ∈ Λ, ∀ τ, (belowIdeal a τ).Small (· ∈ (T ν)) →
        (belowIdeal a τ).Small (· ∈ (spectralExpansion a id C (T ν))) := by
  let L := (Sᶜ : Set I)
  let d (i : L) := a i.val
  let p : L → I := Subtype.val
  have hcard : Nonempty (Λ ↪ Point κ) := by
    rw [← lift_mk_le',show #(Point κ) = κ from mk_ord_toType _,lift_id'.{u,u+1}]
    exact hl
  obtain ⟨f⟩ := hcard
  let X := range f
  let e : Λ ≃ X := Equiv.ofInjective f f.injective
  have hx : #X ≤ κ := (mk_set_le X).trans_eq (mk_ord_toType κ)
  let tests (x : X) := p ⁻¹' T (e.symm x).val
  obtain ⟨B,hB,hb⟩ := spectral_tests_on_tail (a := d) (fun i => hr i.val) hw
    ((mk_set_le L).trans hi) (fun i => ha i.val i.property) hx tests
    (fun x : {ν // Possible d ν} => x.val) (fun x => x.property)
  obtain ⟨C,hC,ext⟩ := HasSpectralSystem.add_rows hr hp hs hB
  refine ⟨C,hC,?_⟩
  intro ν hν τ hh
  have eq : tests (e ⟨ν,hν⟩) = p ⁻¹' T ν := by simp only [tests,Equiv.symm_apply_apply]
  have small : (belowIdeal d τ).Small (· ∈ (p ⁻¹' T ν)) :=
    (below_image_iff p hr (fun i => (mk_set_le L).trans_lt (hp i.val)) _).mp
      ((belowIdeal a τ).subset_small hh (image_preimage_subset p _))
  have bd := hb (e ⟨ν,hν⟩) τ (eq.symm ▸ small)
  rw [eq] at bd
  apply (belowIdeal a _).subset_small (ext _ τ hh univ ?_)
  · rintro i ⟨θ,hθ,h⟩
    exact ⟨θ,trivial,hθ,h⟩
  apply (belowIdeal d τ).subset_small bd
  rintro i ⟨x,_,hv,h⟩
  exact ⟨x,(ht ν hν).test_restrict hr hp hv x.property,h⟩

/-- A partial family with full transfer. The support restriction only
applies to the *inner* list of requested high labels. -/
theorem HasSpectralSystem.inner_table (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : HasSpectralSystem (fun i : S => a i.val))
    (ha : ∀ i ∉ S, κ < a i) (hl : #Λ ≤ lift.{u+1} κ) :
    ∃ C : {ν // Possible a ν} → Set I, SpectralTransfer a (fun x => x.val) C ∧
      ∀ x, (x.val ∈ Λ ∨ x.val ≤ κ) → Generates a x.val (C x) := by
  classical
  let L := (Sᶜ : Set I)
  let d (i : L) := a i.val
  have rd (i) : (d i).IsRegular := hr _
  have pd (i) : #L < d i := (mk_set_le L).trans_lt (hp i.val)
  let D := {ν ∈ Λ | Possible d ν}
  have hD : #D ≤ lift.{u+1} κ := (mk_le_mk_of_subset (sep_subset _ _)).trans hl
  have ft : (range d ∩ Iic κ).Finite := by
    refine Set.finite_empty.subset ?_
    rintro ν ⟨⟨i,rfl⟩,hi⟩
    exact (ha i.val i.property).not_ge hi
  obtain ⟨B,hB,hb⟩ := jech_tests_set (Λ := D) rd pd hD ft (fun _ h => h.2)
  let k (x : D) := x.val
  have tr : SpectralTransfer d k (B ∘ k) := by
    apply SpectralExpansionBound.transfer _ rd pd (fun x => x.property.2)
    refine fun τ _ => ⟨B τ,hB.generates τ,(belowIdeal d _).subset_small
      (hB.generates τ).small ?_⟩
    rintro i ⟨x,hx,hi⟩
    exact hb τ x hx hi
  obtain ⟨C,hC,ext⟩ := HasSpectralSystem.add_rows hr hp hs
    (B := fun x => B x.val) (fun x => hB.generates x.val)
  let W := Λ ∪ Iic κ
  let A (x : {ν // Possible a ν}) := {i | x.val ∈ W ∧ i ∈ C x.val}
  refine ⟨A,?_,?_⟩
  · apply SpectralExpansionBound.transfer _ hr hp (fun x => x.property)
    intro τ hτ
    obtain ⟨T,hT⟩ := progressive_generator hr hp hτ
    have bnd := tr.cross_small rd hr (fun i => (mk_set_le L).trans_lt (hp i)) hT.small
    apply Exists.intro T
    refine ⟨hT,(belowIdeal a _).subset_small (ext T _ hT.small W ?_) ?_⟩
    · apply (belowIdeal d _).subset_small bnd
      rintro i ⟨x,hx,hv,hi⟩
      obtain ⟨j,hj⟩ := x.property.lower rd
      have mem := Or.resolve_right hx (show ¬ x.val ∈ Iic κ from
        fun he => (ha j.val j.property).not_ge (hj.trans he))
      exact ⟨⟨x.val,mem,x.property⟩,hv,hi⟩
    rintro i ⟨x,hx,h,hi⟩
    exact ⟨x.val,h,hx,hi⟩
  intro x hx
  have eq : A x = C x.val := Set.ext fun _ => and_iff_right hx
  rw [eq]
  exact hC _

end InfinitaryCombinatorics.PCF
