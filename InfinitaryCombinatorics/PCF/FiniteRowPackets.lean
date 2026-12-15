import InfinitaryCombinatorics.PCF.TwoBlockWidth
import InfinitaryCombinatorics.PCF.OmegaRowSelection

/-!
# Finite packets instead of a prescribed cofinality at each cut

A global range inclusion on a finite row is not used as an equality
for a product on an initial segment. We first locate the actual tail
labels at a cut, allowing a finite overshoot. Then we cover a final
segment by finitely many of their generators. The same system works
on the full array, without assuming that its whole spectrum is
progressive.

Compare Gitik–Schindler–Shelah, Sh:805, Theorem 2.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {μ κ ν : Cardinal.{u}} {k : I → Cardinal.{u}}
  {B : Cardinal.{u} → Set (I × ℕ)} {n : ℕ}

/-- The global row may use a different coordinate from the cut.
The actual level over κ can be higher than n, but is still finite. -/
theorem finite_level_of_row (hs : κ.IsSingular) (hl : κ < ν)
    (hb : ν < finStep (omegaStep κ) (n+1))
    (hr : ν ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ m ≥ n, ν = finStep κ (m+1) := by
  obtain ⟨j,hj⟩ := hr
  have hj' : finStep (k j) (n+1) = ν := hj
  have hlo : κ ≤ k j :=
    le_of_not_gt fun h => hl.not_ge (hj'.symm.trans_le (finStep_lt h hs _).le)
  have hhi : k j < omegaStep κ :=
    (finStep_strictMono_base (n+1)).lt_iff_lt.mp (hj'.trans_lt hb)
  have hν := hj'.symm.trans_lt (finStep_lt hhi (omegaStep_singular hs.aleph0_le) (n+1))
  obtain ⟨r,hr⟩ := below_omegaStep hν
  obtain ⟨m,hm⟩ := mem_finStep_interval hl hr.le
  exact ⟨m.val,Nat.le_of_succ_le_succ ((finStep_strictMono κ).le_iff_le.mp
    (((finStep_strictMono_base _).monotone hlo).trans_eq (hj'.trans hm))),hm⟩

variable [LinearOrder I] {i : I} {C : Set I}

/-- A uniform finite interval of target heights suffices above a
cutoff. The selected height may depend on j. -/
def RowPacket (k : I → Cardinal.{u}) (B : Cardinal.{u} → Set (I × ℕ))
    (C : Set I) (i : I) (n : ℕ) (ε : I) (r : ℕ) : Prop :=
  ∀ j ∈ C, ε < j → j < i → ∃ m ≥ n, m ≤ r ∧ (j,n+1) ∈ B (finStep (k i) (m+1))

/-- Without a prefix tcf assumption, a tail-label condition yields a
finite packet on the original row of the same generator system. -/
theorem rowPacket_of_labels (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #I < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hB : JechSystem (rowArray k) B)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hl : ∀ T : Set I, T ⊆ C ∩ Iio i → ∀ ν,
      TailWitness (fun j : T => finStep (k j.val) (n+1)) univ (k i) ℵ₀ ν →
        ∃ m ≥ n, ν = finStep (k i) (m+1)) :
    ∃ ε < i, ∃ r, RowPacket k B C i n ε r := by
  classical
  let T := C ∩ Iio i
  let p (j : T) := (j.val,n+1)
  let a (j : T) := finStep (k j.val) (n+1)
  have hr (j : T) : (a j).IsRegular := finStep_regular (hk _) n
  have hprog (j : T) : #T < a j :=
    ((mk_set_le T).trans_lt (hp j.val)).trans (lt_finStep_succ _ _)
  obtain ⟨e⟩ := (show Nonempty (ULift.{u} ℕ ↪ Point (k i)) from
    (show #(ULift.{u} ℕ) = ℵ₀ by simp).trans_le ((hk i).trans_eq (mk_ord_toType _).symm))
  let ht (x : Point (k i)) := n + (Function.invFun e x).down
  let l (x : Point (k i)) := finStep (k i) (ht x + 1)
  have hlist (S : Set T) (_ : #S ≤ k i) (ν) (hν : TailWitness a S (k i) ℵ₀ ν) :
      ν ∈ range l := by
    have hfull : TailWitness a univ (k i) ℵ₀ ν := by
      obtain ⟨h,J,hj,hc,_,hl,ht⟩ := hν
      exact ⟨h,J,hj,hc,J.eventually_of_forall (fun _ => trivial),hl,ht⟩
    obtain ⟨m,hm,he⟩ := hl T Subset.rfl ν hfull
    refine ⟨e ⟨m-n⟩,?_⟩
    simp only [l,ht,Function.leftInverse_invFun e.injective (⟨m-n⟩ : ULift.{u} ℕ),
      Nat.add_sub_of_le hm,he]
  have hgen (ν) : Generates a ν (p ⁻¹' B ν) :=
    (hB.generates ν).comap p (rowArray_regular hk) hprog
  have hσ := (isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le
  obtain ⟨ξ,hξ,F,hF,hcover⟩ := generator_cover_of_local_labels hs isRegular_aleph0 hσ
    hs.cof_ord_lt.le hr hprog hgen hlist (mk_univ.trans_le
      ((mk_set_le T).trans (hp i).le))
  obtain ⟨ε,hε,hξε⟩ := hc i hi _ hξ
  obtain ⟨r,hr⟩ := ((finite_coe_iff.mp (mk_lt_aleph0_iff.mp hF)).image ht).bddAbove
  refine ⟨ε,hε,r,fun j hj he hj' => ?_⟩
  obtain ⟨x,hx,hmem⟩ := hcover ⟨j,hj,hj'⟩ trivial
    (hξε.trans ((hg he).trans (lt_finStep_succ _ _)))
  exact ⟨ht x,Nat.le_add_right _ _,hr (mem_image_of_mem ht hx),hmem⟩

/-- Every sufficiently high finite row admits a packet, assuming
only a short enough jump at the cut. As n increases, the pp ceiling
used at this step increases as well. -/
theorem rowPacket_of_pp (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #I < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hB : JechSystem (rowArray k) B)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hm : μ.IsSingular) (hb : omegaStep (k i) < μ)
    (hw : pseudopower (k i) < finStep (omegaStep (k i)) (n+1))
    (hrow : ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) C τ →
      τ ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ ε < i, ∃ r, RowPacket k B C i n ε r := by
  apply rowPacket_of_labels hk hp hg hc hB hi hs
  intro T hT ν hν
  let f (j : I) := finStep (k j) (n+1)
  have hr (j) : (f j).IsRegular := finStep_regular (hk _) n
  have ha (j : T) : f j.val < k i := finStep_lt (hg (hT j.property).2) hs _
  have hsize : #(univ : Set T) < k i := mk_univ.trans_lt ((mk_set_le T).trans_lt (hp i))
  have hΓ := hν.representable hs hsize (fun j => hr j.val) ha le_rfl
  have hv := (hν.le_pp_of_two_blocks hs (fun j => hr j.val) ha hsize
    (hw.trans (finStep_lt_omegaStep _ _))).trans_lt hw
  apply finite_level_of_row hs hΓ.2.1 hv
  apply hrow _ (hv.trans (finStep_lt hb hm _))
  have hon := (hν.completeOn (T := univ) hs.pos (fun _ _ _ => trivial)).onSupport
    (fun j => hr j.val)
  exact ((onSupport_image_local (Subtype.val : T → I) hr univ (fun j _ =>
    mk_univ.trans_lt (((mk_set_le T).trans_lt (hp _)).trans (lt_finStep_succ _ _)))).mpr hon).mono
    (by rintro _ ⟨j,_,rfl⟩; exact (hT j.property).1)

end InfinitaryCombinatorics.PCF
