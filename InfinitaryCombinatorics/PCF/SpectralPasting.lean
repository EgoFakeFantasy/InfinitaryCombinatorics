import InfinitaryCombinatorics.PCF.SpectralTransfer

/-!
# Pasting full systems across overlapping spectra

Two pieces of the original product may share arbitrary spectral labels.
Simply uniting their rows need not preserve nesting: a label found in the
left half of an outer row might demand new points on the right. Instead
take the stable hull of the union. The cross-product comparison bounds
both pieces of the first expansion on *any* ambient test support.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I J : Type u} {a : I → Cardinal.{u}} {S T : Set I}

/-- One system on all actual labels of the given product. -/
def HasSpectralSystem (a : I → Cardinal.{u}) : Prop :=
  ∃ C, SpectralSystem a (fun x : {ν // Possible a ν} => x.val) C

theorem HasSpectralSystem.comap (h : HasSpectralSystem a)
    (hr : ∀ i, (a i).IsRegular) (p : J → I) (hp : ∀ j, #J < a (p j)) :
    HasSpectralSystem (a ∘ p) := by
  obtain ⟨C,hC⟩ := h
  let q (x : {ν // Possible (a ∘ p) ν}) : {ν // Possible a ν} :=
    ⟨x.val,by
      obtain ⟨hrx,U,hu,hc⟩ := x.property
      have hs : OnSupport (a ∘ p) univ x.val := ⟨U,hu,hu.isProper,hc⟩
      obtain ⟨V,hv,_,ht⟩ := (onSupport_image_local p hr univ
        (fun i _ => (mk_set_le _).trans_lt (hp i))).mpr hs
      exact ⟨hrx,V,hv,ht⟩⟩
  exact ⟨_,hC.reindex p q hr hp⟩

/-- Extend a full system from a subdomain with support-local control of all thresholds. -/
theorem HasSpectralSystem.extend_rows (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : HasSpectralSystem (fun i : S => a i.val)) :
    ∃ C : Cardinal.{u} → Set I,
      (∀ ν, (belowIdeal a (Order.succ ν)).Small (· ∈ (C ν))) ∧
      (∀ ν W, (belowIdeal a (Order.succ ν)).Small W →
        (belowIdeal a ν).Small (· ∈ ((setOf W ∩ S) \ C ν : Set I))) ∧
      ∀ τ W, (belowIdeal a τ).Small W →
        (belowIdeal a τ).Small (· ∈ {i | ∃ ν, OnSupport a (setOf W) ν ∧ i ∈ C ν}) := by
  classical
  let d (i : S) := a i.val
  let p : S → I := Subtype.val
  obtain ⟨B,hB⟩ := hs
  let D (ν) := if h : Possible d ν then B ⟨ν,h⟩ else ∅
  have gen (ν) : Generates d ν (D ν) := by
    by_cases h : Possible d ν
    · rw [show D ν = _ from dif_pos h]
      exact hB.generates ⟨ν,h⟩
    rw [show D ν = ∅ from dif_neg h]
    intro W
    rw [no_jump_indexed (a := d) (fun i => hr i.val) h,diff_empty]
  have pp (i) : #S < a i := (mk_set_le S).trans_lt (hp i)
  have eq (τ) := below_image_iff (τ := τ) p hr (fun i => pp i.val)
  refine ⟨fun ν => p '' D ν,fun ν => (eq _ _).mpr (gen ν).small,?_,?_⟩
  · intro ν W hw
    have pre := (eq _ (p ⁻¹' (setOf W))).mp
      ((belowIdeal a _).subset_small hw (image_preimage_subset p (setOf W)))
    have small := (eq ν _).mpr ((gen ν _).mp pre)
    refine (belowIdeal a _).subset_small small ?_
    rintro i ⟨⟨hi,his⟩,hn⟩
    exact ⟨⟨i,his⟩,⟨hi,fun h => hn ⟨⟨i,his⟩,h,rfl⟩⟩,rfl⟩
  intro τ W hw
  have hx := hB.transfer (fun i => hr i.val) (fun i => pp i.val)
    (fun x => x.property) (fun ν h => ⟨⟨ν,h⟩,rfl⟩)
  have small := (eq τ _).mpr (hx.cross_small (T := setOf W) (fun i => hr i.val) hr pp hw)
  refine (belowIdeal a _).subset_small small ?_
  rintro i ⟨ν,hν,j,hj,rfl⟩
  by_cases h : Possible d ν
  · rw [show D ν = _ from dif_pos h] at hj
    exact ⟨j,⟨⟨ν,h⟩,hν,hj⟩,rfl⟩
  rw [show D ν = ∅ from dif_neg h] at hj
  exact hj.elim

/-- The two original supports may overlap. In particular there is no
separation condition on the possible cofinalities of the two pieces. -/
theorem HasSpectralSystem.of_cover (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hcov : ∀ i, i ∈ S ∨ i ∈ T)
    (hs : HasSpectralSystem (fun i : S => a i.val))
    (ht : HasSpectralSystem (fun i : T => a i.val)) :
    HasSpectralSystem a := by
  obtain ⟨C,c,cs,cx⟩ := HasSpectralSystem.extend_rows hr hp hs
  obtain ⟨D,d,ds,dx⟩ := HasSpectralSystem.extend_rows hr hp ht
  let b := fun x : {ν // Possible a ν} => x.val
  let B := fun x => C (b x) ∪ D (b x)
  have g (x) : Generates a (b x) (B x) := by
    intro W
    constructor
    · intro hw
      apply (belowIdeal a _).subset_small
        ((belowIdeal a _).union_small (cs _ (· ∈ W) hw) (ds _ (· ∈ W) hw))
      rintro i ⟨hi,hn⟩
      exact (hcov i).imp (fun h => ⟨⟨hi,h⟩,fun h => hn (Or.inl h)⟩)
        (fun h => ⟨⟨hi,h⟩,fun h => hn (Or.inr h)⟩)
    intro hw
    have sm : (belowIdeal a (Order.succ (b x))).Small (· ∈ (B x)) :=
      (belowIdeal a _).union_small (c _) (d _)
    apply (belowIdeal a _).subset_small
      ((belowIdeal a _).union_small (below_mono a (Order.le_succ _) _ hw) sm)
    intro i hi
    exact or_iff_not_imp_right.mpr fun h => ⟨hi,h⟩
  have bound : SpectralExpansionBound a b B := by
    intro τ hτ
    let x : {ν // Possible a ν} := ⟨τ,hτ⟩
    refine ⟨_,g x,(belowIdeal a _).subset_small ((belowIdeal a _).union_small
      (cx _ _ (g x).small) (dx _ _ (g x).small)) ?_⟩
    rintro i ⟨y,hy,hy'⟩
    exact hy'.imp (fun h => ⟨b y,hy,h⟩) (fun h => ⟨b y,hy,h⟩)
  exact ⟨_,bound.system hr hp (fun ν h => ⟨⟨ν,h⟩,rfl⟩) g⟩

end InfinitaryCombinatorics.PCF
