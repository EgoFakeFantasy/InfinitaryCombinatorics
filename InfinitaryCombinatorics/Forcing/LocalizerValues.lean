import InfinitaryCombinatorics.Forcing.LocalizerNames
import InfinitaryCombinatorics.Forcing.StemValues

/-! Bounded escape and single-step calculations for localization.
A free slot in each sufficiently late row lets us prescribe the
residue of its largest entry, independently of the old requests. -/
namespace InfinitaryCombinatorics.Forcing.Localizer
open Set Cardinal

variable {h : ℕ → ℕ}

theorem prescribe (p : Poset h) (n : ℕ) (hn : len p ≤ n)
    (room : (req p).card < h n) (a : ℕ)
    (ha : ((req p).image (fun f => f n)).sup id ≤ a) :
    ∃ q ≤ p, ∃ l : n < len q, highest h n (digit q n l) = a := by
  classical
  let row (i : ℕ) := (req p).image (fun f => f i)
  let cell (i : ℕ) := if i = n then insert a (row i) else row i
  have fit (i) (li : len p ≤ i) : (cell i).card ≤ h i := by
    unfold cell
    split
    · subst i
      exact (Finset.card_insert_le _ _).trans
        ((Nat.succ_le_succ Finset.card_image_le).trans room)
    · exact Finset.card_image_le.trans (by have := p.property i li; change 2 * (req p).card ≤ h i at this; omega)
  let x (i : Fin (n+1)) : NatSlot h i.val :=
    if e : i.val < len p then digit p i.val e else ⟨cell i.val,fit _ (not_lt.mp e)⟩
  let q : Poset h := ⟨(⟨n+1,x⟩,req p),fun i hi => p.property i (hn.trans ((Nat.le_succ n).trans hi))⟩
  refine ⟨q,⟨hn.trans (Nat.le_succ n),Finset.Subset.refl _,?_,?_⟩,Nat.lt_succ_self _,?_⟩
  · intro i hi l
    exact dite_eq_left hi
  · intro i li hi f hf
    change f i ∈ (x ⟨i,hi⟩).val
    simp only [x,dite_eq_right (not_lt.mpr li)]
    have m : f i ∈ row i := Finset.mem_image_of_mem _ hf
    unfold cell
    split
    · exact Finset.mem_insert_of_mem m
    · exact m
  · change (x ⟨n,Nat.lt_succ_self n⟩).val.sup id = a
    simp only [x,dite_eq_right (not_lt.mpr hn),cell,ite_true,Finset.sup_insert,id_eq]
    exact sup_eq_left.mpr ha

/-- Even a name bounded by the requested width can escape every
ground slalom of that width below every condition. -/
theorem not_laverAt (grow : Grows h) (k : ℕ → ℕ) : ¬ LaverAt (Algebra h) k := by
  intro lav
  let f (n : ℕ) (s : NatSlot h n) := highest h n s % (k n + 1)
  let v := mapName (E := fun _ => ℕ) f (generic h)
  have hv := (partition grow).map (E := fun _ => ℕ) f
  have bound (n) : ⊤ ≤ belowAt v n (k n) := by
    refine ((partition grow).1 n).ge.trans (iSup_le fun s => ?_)
    exact le_iSup_of_le (f n s) (le_iSup_of_le
      (Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))) (le_mapName f (generic h) n s))
  obtain ⟨b,_,nz,t,cap⟩ := lav v hv ⊤ top_ne_bot k bound
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ nz
  obtain ⟨m,hm⟩ := grow (req p).card
  let n := max m (len p)
  let M := ((req p).image (fun g => g n)).sup id
  have sub : Finset.range (k n + 1) ⊆ t.val n := by
    intro a ha
    obtain ⟨q,qp,e,u⟩ := prescribe p n (le_max_right _ _) (hm n (le_max_left _ _))
      (a + (k n + 1) * M) ((Nat.le_mul_of_pos_left M (Nat.succ_pos _)).trans (Nat.le_add_left _ _))
    have eq : f n (digit q n e) = a := by
      unfold f
      rw [u,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
    have le : cone q ≤ v n a := by
      rw [← eq]
      exact (PrefixNames.decides (D := NatSlot h) len digit e).trans
        (le_mapName f (generic h) n _)
    have pos : cone q ⊓ v n a ≠ ⊥ := by rw [inf_eq_left.mpr le]; exact cone_pos _
    exact event_of_compatible (T := (· ∈ t.val n)) hv pos
      ((cone_mono qp).trans (l.trans (cap n)))
  have bad := (Finset.card_le_card sub).trans (t.property n)
  rw [Finset.card_range] at bad
  exact Nat.not_succ_le_self _ bad

theorem not_laver (grow : Grows h) : ¬ LaverProperty (Algebra h) :=
  fun l => not_laverAt grow Nat.succ (l _ Nat.succ_pos
    (Filter.tendsto_atTop_mono (fun n => Nat.le_succ n) Filter.tendsto_id))

theorem invariants_ch (grow : Grows h) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    BaireSlalomValues (Algebra h) ℵ₁ ∧ SplittingValues (Algebra h) ℵ₁ ∧
    FamilyValues (Algebra h) ℵ₁ := by
  have cc := (sigmaLinked grow).knaster.ccc
  exact ⟨cc.properOnClub.baire_slalom_ch (size h) ch,
    cc.properOnClub.splitting_ch (size h) ch,cc.families_ch (size h) ch⟩

end InfinitaryCombinatorics.Forcing.Localizer
