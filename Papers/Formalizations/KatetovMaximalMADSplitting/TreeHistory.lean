import Formalizations.KatetovMaximalMADSplitting.Nodes

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set MADTheory SetIdeal Cardinal

variable {P : Type} [Monoid P] (M : MapSystem P) (J : SetIdeal ℕ) (E : SIndex → Set ℕ)

/-- A numbered task belongs to the node nodeAt which it was scheduled. Its
success predicate is preserved by all later strengthenings; a successful
strengthening continues to have finitely many active maps. -/
structure JobSpec where
  done : Node M J E → ℕ → Node M J E → Prop
  persists : ∀ base k a b, Node.Strengthens M J E b a → done base k a → done base k b
  solve : ∀ base k a, Node.Strengthens M J E a base → a.active.Finite →
    ∃ b : Node M J E, Node.Strengthens M J E b a ∧ b.active.Finite ∧ done base k b

variable (F : JobSpec M J E)

theorem JobSpec.solve_finite {T : Type} (base : T → Node M J E) (number : T → ℕ)
    (a : Node M J E) (ha : a.active.Finite) (U : Set T) (hU : U.Finite)
    (hbase : ∀ t ∈ U, Node.Strengthens M J E a (base t)) :
    ∃ b : Node M J E, Node.Strengthens M J E b a ∧ b.active.Finite ∧
      ∀ t ∈ U, F.done (base t) (number t) b := by
  classical
  induction U,hU using Set.Finite.induction_on with
  | empty =>
    exact ⟨a,Node.strengthens_refl M J E a,ha,by simp⟩
  | @insert t U ht hU ih =>
    obtain ⟨b,hb,hbf,hbd⟩ := ih (fun t ht => hbase t (mem_insert_of_mem _ ht))
    obtain ⟨c,hc,hcf,hcd⟩ := F.solve (base t) (number t) b
      (Node.strengthens_trans M J E hb (hbase t (mem_insert _ _))) hbf
    refine ⟨c,Node.strengthens_trans M J E hc hb,hcf,?_⟩
    intro z hz
    rcases mem_insert_iff.mp hz with rfl|hz
    · exact hcd
    · exact F.persists _ _ _ _ hc (hbd z hz)

abbrev PathAt (n : ℕ) := {s : List Bool // s.length = n}

instance pathAtFinite (n : ℕ) : Finite (PathAt n) := by
  let f : PathAt n → Fin n → Bool := fun s i => s.val[i.val]'(s.property.symm ▸ i.isLt)
  apply Finite.of_injective f
  intro s t h
  apply Subtype.ext
  apply List.ext_getElem
  · rw [s.property,t.property]
  · intro i hs ht
    exact congrFun h ⟨i,s.property ▸ hs⟩

/-- A finite history records all levels through n, using total storage on
finite strings; no coherence requirement is placed on as-yet unused strings. -/
structure TreeHistory (n : ℕ) where
  nodeAt : List Bool → Node M J E
  finite : ∀ s, s.length ≤ n → (nodeAt s).active.Finite
  below : ∀ s, s.length ≤ n → ∀ m ≤ s.length,
    Node.Strengthens M J E (nodeAt s) (nodeAt (s.take m))
  separated : ∀ s t, s.length = t.length → s.length ≤ n → s ≠ t →
    ∀ q ∈ (nodeAt s).active, q ∈ (nodeAt t).active →
      ((nodeAt s).label q).Incompatible ((nodeAt t).label q)
  served : ∀ s, s.length ≤ n → ∀ m < s.length, ∀ k < s.length,
    F.done (nodeAt (s.take m)) k (nodeAt s)

def TreeHistory.init (a : Node M J E) (ha : a.active.Finite) : TreeHistory M J E F 0 where
  nodeAt _ := a
  finite _ _ := ha
  below _ _ _ _ := Node.strengthens_refl M J E a
  separated s t he hs hn := False.elim (hn (by
    have hs' : s = [] := List.length_eq_zero_iff.mp (by omega)
    have ht' : t = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hs',ht']))
  served _ hs _ hm _ _ := by omega

theorem TreeHistory.extend {n : ℕ} (H : TreeHistory M J E F n)
    (hSplit : ∀ (a : Node M J E) q, q ∈ a.active → ∃ i, a.CanSplit M J E q i) :
    ∃ H' : TreeHistory M J E F (n+1), ∀ s, s.length ≤ n → H'.nodeAt s = H.nodeAt s := by
  classical
  have hex (s : PathAt (n+1)) : ∃ a : Node M J E,
      Node.Strengthens M J E a (H.nodeAt (s.val.take n)) ∧ a.active.Finite ∧
      ∀ m ≤ n, ∀ k ≤ n, F.done (H.nodeAt (s.val.take m)) k a := by
    let U := Set.Iic n ×ˢ Set.Iic n
    have hU : U.Finite := (finite_Iic _).prod (finite_Iic _)
    have hlen : (s.val.take n).length = n := by simp [List.length_take,s.property]
    obtain ⟨a,ha,haf,hd⟩ := F.solve_finite M J E
      (fun t : ℕ × ℕ => H.nodeAt (s.val.take t.1)) Prod.snd
      (H.nodeAt (s.val.take n)) (H.finite _ hlen.le) U hU
      (by
        intro t ht
        have hv : t.1 ≤ n := ht.1
        have hh := H.below (s.val.take n) hlen.le t.1 (by rw [hlen]; exact hv)
        simpa [List.take_take,min_eq_left hv] using hh)
    exact ⟨a,ha,haf,fun m hm k hk => hd (m,k) ⟨hm,hk⟩⟩
  choose a ha haf hd using hex
  obtain ⟨b,hba,hbact,hbsep⟩ := separate_layer M J E a haf hSplit
  let new (s : List Bool) := if hs : s.length = n+1 then b ⟨s,hs⟩ else H.nodeAt s
  have old (s : List Bool) (hs : s.length ≤ n) : new s = H.nodeAt s := by
    simp [new,show s.length ≠ n+1 by omega]
  have fresh (s : List Bool) (hs : s.length = n+1) : new s = b ⟨s,hs⟩ := by
    simp [new,hs]
  have hdesc (s : PathAt (n+1)) :
      Node.Strengthens M J E (b s) (H.nodeAt (s.val.take n)) :=
    Node.strengthens_trans M J E (hba s) (ha s)
  refine ⟨⟨new,?_,?_,?_,?_⟩,old⟩
  · intro s hs
    by_cases h : s.length ≤ n
    · rw [old s h]; exact H.finite s h
    · have he : s.length = n+1 := by omega
      rw [fresh s he,hbact]
      exact haf _
  · intro s hs m hm
    by_cases h : s.length ≤ n
    · have ht : (s.take m).length ≤ n := by simp [List.length_take]; omega
      rw [old s h,old _ ht]
      exact H.below s h m hm
    · have he : s.length = n+1 := by omega
      by_cases hmn : m ≤ n
      · have ht : (s.take m).length ≤ n := by simp [List.length_take]; omega
        have hlen : (s.take n).length = n := by simp [List.length_take,he]
        rw [fresh s he,old _ ht]
        apply Node.strengthens_trans M J E (hdesc ⟨s,he⟩)
        have hh := H.below (s.take n) hlen.le m (by rw [hlen]; exact hmn)
        simpa [List.take_take,min_eq_left hmn] using hh
      · have hh : m = s.length := by omega
        rw [hh,List.take_length]
        exact Node.strengthens_refl M J E _
  · intro s t he hs hn q hq hq'
    by_cases h : s.length ≤ n
    · have ht : t.length ≤ n := by omega
      rw [old s h] at hq
      rw [old t ht] at hq'
      rw [old s h,old t ht]
      exact H.separated s t he h hn q hq hq'
    · have h₁ : s.length = n+1 := by omega
      have h₂ : t.length = n+1 := by omega
      rw [fresh s h₁] at hq
      rw [fresh t h₂] at hq'
      rw [fresh s h₁,fresh t h₂]
      exact hbsep ⟨s,h₁⟩ ⟨t,h₂⟩ (fun h => hn (congrArg Subtype.val h)) q hq hq'
  · intro s hs m hm k hk
    by_cases h : s.length ≤ n
    · have ht : (s.take m).length ≤ n := by simp [List.length_take]; omega
      rw [old s h,old _ ht]
      exact H.served s h m hm k hk
    · have he : s.length = n+1 := by omega
      have ht : (s.take m).length ≤ n := by simp [List.length_take]; omega
      rw [fresh s he,old _ ht]
      exact F.persists _ _ _ _ (hba ⟨s,he⟩)
        (hd ⟨s,he⟩ m (by omega) k (by omega))


noncomputable def buildHistory (a : Node M J E) (ha : a.active.Finite)
    (hSplit : ∀ (a : Node M J E) q, q ∈ a.active → ∃ i, a.CanSplit M J E q i) :
    ∀ n, TreeHistory M J E F n
  | 0 => TreeHistory.init M J E F a ha
  | n+1 => (TreeHistory.extend M J E F (buildHistory a ha hSplit n) hSplit).choose

theorem history_stable (a : Node M J E) (ha : a.active.Finite)
    (hSplit : ∀ (a : Node M J E) q, q ∈ a.active → ∃ i, a.CanSplit M J E q i)
    (n : ℕ) (s : List Bool) (hs : s.length ≤ n) :
    (buildHistory M J E F a ha hSplit (n+1)).nodeAt s =
      (buildHistory M J E F a ha hSplit n).nodeAt s :=
  (TreeHistory.extend M J E F (buildHistory M J E F a ha hSplit n) hSplit).choose_spec s hs

theorem history_stable_le (a : Node M J E) (ha : a.active.Finite)
    (hSplit : ∀ (a : Node M J E) q, q ∈ a.active → ∃ i, a.CanSplit M J E q i)
    (s : List Bool) {n m : ℕ} (hs : s.length ≤ n) (hm : n ≤ m) :
    (buildHistory M J E F a ha hSplit m).nodeAt s =
      (buildHistory M J E F a ha hSplit n).nodeAt s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    change (buildHistory M J E F a ha hSplit (n+k+1)).nodeAt s = _
    rw [history_stable M J E F a ha hSplit _ _ (by omega),ih]

/-- The resulting complete infinite binary tree, with all numbered ancestor
jobs completed eventually on every branch. -/
structure CompletedTree where
  nodeAt : List Bool → Node M J E
  finite : ∀ s, (nodeAt s).active.Finite
  below : ∀ s m, m ≤ s.length → Node.Strengthens M J E (nodeAt s) (nodeAt (s.take m))
  separated : ∀ s t, s.length = t.length → s ≠ t →
    ∀ q ∈ (nodeAt s).active, q ∈ (nodeAt t).active →
      ((nodeAt s).label q).Incompatible ((nodeAt t).label q)
  served : ∀ s m, m < s.length → ∀ k < s.length, F.done (nodeAt (s.take m)) k (nodeAt s)

noncomputable def buildTree (a : Node M J E) (ha : a.active.Finite)
    (hSplit : ∀ (a : Node M J E) q, q ∈ a.active → ∃ i, a.CanSplit M J E q i) :
    CompletedTree M J E F := by
  let H := buildHistory M J E F a ha hSplit
  let T (s : List Bool) := (H s.length).nodeAt s
  have heq (s : List Bool) (m : ℕ) (hm : s.length ≤ m) : (H m).nodeAt s = T s :=
    history_stable_le M J E F a ha hSplit s le_rfl hm
  refine ⟨T,fun s => (H s.length).finite s le_rfl,?_,?_,?_⟩
  · intro s m hm
    have h := (H s.length).below s le_rfl m hm
    rw [heq s s.length le_rfl,heq (s.take m) s.length (by simp [List.length_take])] at h
    exact h
  · intro s t heq' hn q hq hq'
    have hh := (H s.length).separated s t heq' le_rfl hn q
    rw [heq s s.length le_rfl,heq t s.length heq'.ge] at hh
    exact hh hq hq'
  · intro s m hm k hk
    have h := (H s.length).served s le_rfl m hm k hk
    rw [heq s s.length le_rfl,heq (s.take m) s.length (by simp [List.length_take])] at h
    exact h

theorem buildTree_root (a : Node M J E) (ha : a.active.Finite)
    (hSplit : ∀ (a : Node M J E) q, q ∈ a.active → ∃ i, a.CanSplit M J E q i) :
    (buildTree M J E F a ha hSplit).nodeAt [] = a := rfl

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
