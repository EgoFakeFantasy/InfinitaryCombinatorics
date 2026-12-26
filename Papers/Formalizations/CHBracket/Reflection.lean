import Formalizations.CHBracket.Trace

/-!
# Joint colour and address supports, and reflection to a vertex
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Forcing
noncomputable section
variable {P Q V G C : Type} [Preorder P] [Preorder Q] {h : Measure V P}
  {W : Window Q P} {J : Chart Q}

/-- The restrictions constitute a predense family below the condition. -/
def Fronts.Covers (F : Fronts Q G) : Prop :=
  ∀ g q t, t ≤ q → ∃ r ≤ t, ∃ σ, r ≤ F.atFace g σ q

namespace Trace

variable (L : Trace h W J) (c : PairColoring V C)

def cell (i : V) (a : Z × C) (n : ℕ) : Set V :=
  {j | L.active j ∧ Close n a.1 (L.label j) ∧ c.color i j = a.2}

theorem cell_sub (i : V) (a : Z × C) {n m : ℕ} (l : n ≤ m) :
    L.cell c i a m ⊆ L.cell c i a n :=
  fun _ u => ⟨u.1,u.2.1.shorten l,u.2.2⟩

def joint (i : V) (q : Q) : Set (Z × C) :=
  {a | ∀ n, cone (W.emb q) ⊓ h (L.cell c i a n) ≠ ⊥}

theorem joint_mono (i : V) : Monotone (L.joint c i) :=
  fun _ _ l _ u n e => u n <| bot_unique
    ((inf_le_inf_right _ (cone_mono (W.mono l))).trans_eq e)

theorem joint_proj (H : SmallComplete h) (i : V) (q : Q)
    (a : Z × C) (u : a ∈ L.joint c i q) : a.1 ∈ J.possible q := by
  refine L.support (fun n e => u n <| bot_unique ?_) H
  exact (inf_le_inf_left _ (OrderHomClass.mono h
    (show L.cell c i a n ⊆ {j | L.active j ∧ Close n a.1 (L.label j)}
      from fun _ r => ⟨r.1,r.2.1⟩))).trans_eq e

theorem joint_cover {F : Fronts Q G} (cover : F.Covers) (i : V) (q : Q) (g : G)
    (a : Z × C) (u : a ∈ L.joint c i q) :
    ∃ σ, a ∈ L.joint c i (F.atFace g σ q) := by
  by_contra! bad
  have fail (σ : F.Face g) :
      ∃ n, cone (W.emb (F.atFace g σ q)) ⊓ h (L.cell c i a n) = ⊥ :=
    by_contra fun e => bad σ fun n hn => e ⟨n,hn⟩
  choose k hk using fail
  obtain ⟨n,hn⟩ := Finite.exists_le k
  obtain ⟨t,lt,ht⟩ := W.meets (u n)
  obtain ⟨r,lr,σ,le⟩ := cover _ _ _ lt
  have l : cone (W.emb r) ≤ h (L.cell c i a (k σ)) :=
    (ht.down (W.mono lr)).trans (OrderHomClass.mono _ (L.cell_sub c i a (hn σ)))
  exact cone_pos _ (bot_unique ((le_inf (cone_mono (W.mono le)) l).trans_eq (hk σ)))

def data (H : SmallComplete h) {F : Fronts Q G} (cover : F.Covers) :
    Observations V Q G C where
  front := F
  chart := J
  active := L.active
  label := L.label
  outcome := L.joint c
  mono := L.joint_mono c
  proj := L.joint_proj c H
  cover := L.joint_cover c cover

theorem joint_large [Finite C] (H : SmallComplete h) (i : V) (q : Q) :
    Holds h (W.emb q) (fun j => (L.label j,c.color i j) ∈ L.joint c i q) := by
  have each (n) : Holds h (W.emb q) (fun j =>
      cone (W.emb q) ⊓ h (L.cell c i (L.label j,c.color i j) n) ≠ ⊥) := by
    let k (j : V) := (clip n (L.label j).1,clip n (L.label j).2,c.color i j)
    refine (H.cell k (L.live q)).mono fun j u e => u (bot_unique ?_)
    have sub : {b | L.active b ∧ k b = k j} ⊆ L.cell c i (L.label j,c.color i j) n := by
      rintro b ⟨active,e⟩
      simp only [k,Prod.mk.injEq] at e
      exact ⟨active,⟨Agree.of_clip e.1.symm,Agree.of_clip e.2.1.symm⟩,e.2.2⟩
    exact (inf_le_inf_left _ (OrderHomClass.mono h sub)).trans_eq e
  exact H.countable each

theorem reflects [LinearOrder V] [Finite C] (H : SmallComplete h)
    (unbd : UnboundedAt h) {F : Fronts Q G} (cover : F.Covers) :
    Reflects (L.data c H cover) (largeFilter h) c := by
  intro q B hB S hS
  have : Countable B := hB.to_subtype
  have all (i : B) := (unbd (W.emb q) i.val).and (L.joint_large c H i.val q)
  have mem : Holds h (W.emb q) (fun j => j ∈ S) :=
    large_iff.mp (show ∀ᶠ j in largeFilter h, j ∈ S from hS) _
  obtain ⟨j,hj,active,poss,e⟩ :=
    (mem.and ((L.live q).and ((L.possible H q).and (H.countable all)))).witness
  exact ⟨j,hj,active,poss,fun i hi => e ⟨i,hi⟩⟩

theorem palette {i : V} {q : Q} {D : Set C}
    (u : Holds h (W.emb q) (fun j => c.color i j ∈ D)) :
    ∀ a ∈ L.joint c i q, a.2 ∈ D := by
  intro a e
  obtain ⟨j,hj,_,_,eq⟩ := u.witness_below (e 0)
  exact eq ▸ hj

end Trace
end
end InfinitaryCombinatorics.Formalizations.CHBracket
