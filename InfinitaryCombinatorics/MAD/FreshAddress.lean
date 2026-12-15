import InfinitaryCombinatorics.MAD.PositiveAddress

/-!
# Positive diagonal with no old extension

At every positive split choose either side. A single old label
can read at most one infinite bit sequence. A positive diagonal
of the resulting descending sets retains **all** the choices,
so we may use its actual first split instead of putting a
regularity assumption on the splitting number.
-/
namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants

def FreshAt (H : Set Tag) (D : Path) (i : SIndex) : Prop :=
  ∀ t ∈ H, i ≤ t.stop → ¬ Agree t.path D i

def Follows (σ : Scheme) (H : Set Tag) (t : Tag) : Prop :=
  ∀ j < t.stop, (t.path j = cut σ H t.path j ∨ t.path j = (cut σ H t.path j)ᶜ) ∧
    AlmostSubset t.carrier (t.path j)

variable (σ : Scheme) {H : Set Tag} {A : Set (Set ℕ)} (ha : ADFamily A)
    {X : Set ℕ}

theorem fresh_address (hc : #H < 𝔠) (hx : ¬ InIdeal A X) :
    ∃ Y : Set ℕ, Y ⊆ X ∧ ∃ hy : ¬ InIdeal A Y,
      FreshAt H (address σ H A Y) (stop σ H ha hy) := by
  classical
  let V := {X : Set ℕ // ¬ InIdeal A X}
  let go (x : V) (w : Bool) : V := ⟨fork σ H ha x.property w,fork_pos σ H ha x.property w⟩
  let Q (f : ℕ → Bool) (n : ℕ) : V := Nat.rec (motive := fun _ => V) ⟨X,hx⟩
    (fun n a => go a (f n)) n
  let d (v : V) := stop σ H ha v.property
  let S (v : V) := cut σ H (address σ H A v.val) (d v)
  let reads (u : Tag) (f : ℕ → Bool) :=
    ∀ n, d (Q f n) < u.stop ∧ u.path (d (Q f n)) = side (S (Q f n)) (f n)
  have unique (u f g) (h : reads u f) (k : reads u g) : f = g := by
    have step (n) (he : Q f n = Q g n) : f n = g n := by
      have l := (h n).2
      rw [he] at l
      have eq := l.symm.trans (k n).2
      have eq' := Set.ext_iff.mp eq 0
      revert eq'
      cases f n <;> cases g n <;> simp [side]
    funext n
    apply step
    induction n with
    | zero => rfl
    | succ n ih =>
      change go (Q f n) (f n) = go (Q g n) (g n)
      rw [step n ih,ih]
  have free : ∃ f, ∀ u ∈ H, ¬ reads u f := by
    by_contra! hn
    choose u hm h using hn
    have inj : Function.Injective (fun f => (⟨u f,hm f⟩ : H)) := by
      intro f g e
      have he : u f = u g := congrArg Subtype.val e
      exact unique _ f g (h f) (he.symm ▸ h g)
    apply hc.not_ge
    simpa only [mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0] using mk_le_of_injective inj
  obtain ⟨f,hf⟩ := free
  have dec : Antitone (fun n => (Q f n).val) :=
    antitone_nat_of_succ_le fun n => inter_subset_left
  obtain ⟨Y,hy,v⟩ := positive_diagonal ha dec fun n => (Q f n).property
  have h : ¬ InIdeal A (Y ∩ X) := by
    intro r
    apply hy
    exact (r.union (inIdeal_of_finite A (v 0))).mono fun _ m =>
      or_iff_not_imp_right.mpr fun b => ⟨m,not_not.mp fun z => b ⟨m,z⟩⟩
  refine ⟨Y ∩ X,inter_subset_right,h,?_⟩
  intro u hu he agree
  apply hf u hu
  intro n
  obtain ⟨l,w⟩ := fork_code σ H ha (Q f n).property h (f n)
    ((almostSubset_of_subset inter_subset_left).trans (v (n+1)))
  exact ⟨l.trans_le he,(agree _ l).trans w⟩

theorem tag_follows (H : Set Tag) (hx : ¬ InIdeal A X)
    {a : Set ℕ} (sub : a ⊆ X) (o : a ∈ Orthogonal A) :
    Follows σ H ⟨a,stop σ H ha hx,address σ H A X⟩ := by
  intro j l
  constructor
  · change address σ H A X j = _ ∨ address σ H A X j = _
    rw [address_at σ H A X j]
    exact pick_cases _ _ _
  · have s := early_small σ H ha hx l
    have e := orthogonal_generated_iff.mpr o (X \ address σ H A X j) s
    exact e.subset fun _ h => ⟨h.1,sub h.1,h.2⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
