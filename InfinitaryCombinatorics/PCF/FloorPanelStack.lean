import InfinitaryCombinatorics.PCF.FloorPanelCarrier

/-!
# Construct a nested trace stack inside a persistent floor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
structure FloorPanelStack (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) (d : ℕ)
    (Y₀ : ℕ → Set (Point δ)) : Prop extends PanelStack k μ B R Y₀ where
  plateau : ∀ l, TracePlateau k μ B (Y₀ l) d
  support : ∀ l, Y₀ l ⊆ terminalFloor k B R d

theorem PersistentFloor.stack (h : PersistentFloor k μ B R d)
    (hr : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k)
    (hRD : R ⊆ D) (hR : IsClub R) :
    ∃ Y₀, FloorPanelStack k μ B R d Y₀ ∧
      ∃ A ⊆ R, IsClub A ∧ terminalFloor k B A d ⊆ ⋂ l, Y₀ l := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  let Z := {T : Set (Point δ) // IsClub T ∧ T ⊆ R}
  let F (T : Z) := terminalFloor k B T.val d
  have hp (T : Z) := h.plateau hr hd hu hk hg hc hRD T.property.2 T.property.1
  have aux (T : Z) : ∃ S : Z, F S ⊆ F T ∧
      ∀ i U, CutLaw (F S) i U → ∃ V b, TerminalPanel k μ B (F T) i U V b := by
    obtain ⟨L,hL,hx⟩ := (hp T).anchor_step hd hu hk hr.system
    refine ⟨⟨T.val ∩ L,T.property.1.inter hcf hL,inter_subset_left.trans T.property.2⟩,
      fun _ ht => ⟨ht.1.1,ht.2⟩,?_⟩
    exact fun i U hU => hx i U (hU.enlarge fun _ ht => ⟨⟨ht.1.1,ht.2⟩,ht.1.2⟩)
  choose a ha hb using aux
  let z : ℕ → Z := Nat.rec ⟨R,hR,Subset.rfl⟩ (fun _ => a)
  have hs (l) : F (z l) ⊆ terminalFloor k B R d :=
    fun _ ht => ⟨(z l).property.2 ht.1,ht.2⟩
  refine ⟨fun l => F (z l),⟨⟨antitone_nat_of_succ_le (fun l => ha (z l)),
    fun l _ ht => (hs l ht).1,fun l => hb (z l)⟩,fun l => hp (z l),hs⟩,
    ⋂ l, (z l).val,?_,IsClub.iInter hcf hω (fun l => (z l).property.1),?_⟩
  · exact (iInter_subset _ 0).trans (z 0).property.2
  exact fun _ ht => mem_iInter.mpr fun l => ⟨mem_iInter.mp ht.1 l,ht.2⟩

end InfinitaryCombinatorics.PCF
