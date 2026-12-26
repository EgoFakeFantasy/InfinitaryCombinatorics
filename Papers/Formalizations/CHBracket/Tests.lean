import Formalizations.CHBracket.Pruning

/-!
# Coding every clopen test sequence in a single closed graph family

For each input bit i reserve one position for the first real and one
position for each possible clopen test. All these positions are on
the tail coordinate π i. This replaces run-length coding by a fixed
injection. Unused bits are zero and every input bit is recoverable.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set TopologicalSpace
open scoped Classical
noncomputable section

abbrev Test := C(X,Bool)
abbrev Tests := ℕ → Test

theorem countable_tests : Countable Test := by
  have : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  let U (t : Test) : Clopens X := ⟨t ⁻¹' {true},(continuous_bool_rng true).mp t.continuous⟩
  apply Function.Injective.countable (f := U)
  intro a b e
  apply ContinuousMap.ext
  intro x
  have h : a x = true ↔ b x = true :=
    show x ∈ U a ↔ x ∈ U b by rw [e]
  cases ha : a x <;> cases hb : b x <;> simp_all

def answers (V : Tests) (z : X) : X := fun k => V k z

theorem answers_continuous (V : Tests) : Continuous (answers V) :=
  continuous_pi fun k => (V k).continuous

abbrev Slot := ℕ × Option Test

variable {I : Type} {π : ℕ → I}

structure Layout (π : ℕ → I) where
  pos : Slot ↪ ℕ
  same (s : Slot) : π (pos s) = π s.1

theorem layout_exists {I : Type} [LinearOrder I] {π : ℕ → I} (fair : Fair π) :
    Nonempty (Layout π) := by
  have : Countable Test := countable_tests
  obtain ⟨code,hcode⟩ := Countable.exists_injective_nat Slot
  have inf (i : I) : Infinite {n // π n = i} := infinite_coe_iff.mpr
    (infinite_of_not_bddAbove (by
      rintro ⟨b,hb⟩
      obtain ⟨n,hn,e⟩ := fair i (b+1)
      exact Nat.not_succ_le_self b (hn.trans (hb (show n ∈ {m | π m = i} from e)))))
  let e (i : I) := Infinite.natEmbedding {n // π n = i}
  let p (s : Slot) := (e (π s.1) (code s)).val
  have same (s : Slot) : π (p s) = π s.1 := (e _ _).property
  have inj : Function.Injective p := by
    intro s t h
    have eq := (same s).symm.trans ((congrArg π h).trans (same t))
    unfold p at h
    rw [eq] at h
    exact hcode ((e _).injective (Subtype.ext h))
  exact ⟨⟨⟨p,inj⟩,same⟩⟩

namespace Layout
variable (L : Layout π)

def put (f : Slot → Bool) : X := Function.extend L.pos f (fun _ => false)

@[simp] theorem put_pos (f : Slot → Bool) (s : Slot) : L.put f (L.pos s) = f s :=
  L.pos.injective.extend_apply _ _ _

theorem put_off (f : Slot → Bool) {k : ℕ} (hk : k ∉ range L.pos) :
    L.put f k = false := Function.extend_apply' _ _ _ hk

theorem put_cont {Y : Type} [TopologicalSpace Y] {f : Y → Slot → Bool}
    (h : ∀ s, Continuous (fun y => f y s)) : Continuous (fun y => L.put (f y)) := by
  refine continuous_pi fun k => ?_
  by_cases hk : k ∈ range L.pos
  · obtain ⟨s,rfl⟩ := hk
    simp only [put_pos]
    exact h s
  simp only [put_off L _ hk]
  exact continuous_const

def headBits (V : Tests) (u : X) (s : Slot) : Bool :=
  match s.2 with
  | none => u s.1
  | some T => decide (T = V s.1)

def tailBits (V : Tests) (v : X) (s : Slot) : Bool :=
  if s.2 = some (V s.1) then v s.1 else false

def code (V : Tests) (x : Z) : Z := (L.put (headBits V x.1),L.put (tailBits V x.2))

theorem code_cont (V : Tests) : Continuous (L.code V) := by
  apply Continuous.prodMk
  · apply put_cont
    rintro ⟨i,_|T⟩
    · exact (continuous_apply i).comp continuous_fst
    exact continuous_const
  · apply put_cont
    intro s
    by_cases h : s.2 = some (V s.1)
    · simp only [tailBits,h,↓reduceIte]
      exact (continuous_apply s.1).comp continuous_snd
    simp only [tailBits,h,↓reduceIte]
    exact continuous_const

theorem code_iterated [LinearOrder I] (V : Tests) : Iterated π (L.code V) where
  cont := L.code_cont V
  first a b := by
    constructor
    · intro h
      funext i
      have he := congrFun h (L.pos (i,none))
      simpa only [code,put_pos,headBits] using he
    intro h
    simp only [code,h]
  atCut a b _ i := by
    constructor
    · intro h m hm
      have e := h (L.pos (m,some (V m))) (by rw [L.same]; exact hm)
      simpa only [code,put_pos,tailBits,↓reduceIte] using e
    intro h m hm
    by_cases he : m ∈ range L.pos
    · obtain ⟨s,rfl⟩ := he
      rw [L.same] at hm
      simp only [code,put_pos,tailBits,h _ hm]
    simp only [code,L.put_off _ he]

/-- All the history bits imposed by a selector z and a first address u. -/
def history (z u : X) : X :=
  L.put fun s => match s.2 with
  | none => false
  | some T => u (L.pos s) && T z

theorem history_cont : Continuous (fun a : X × X => L.history a.1 a.2) := by
  apply put_cont
  rintro ⟨i,_|T⟩
  · exact continuous_const
  have and_cont : Continuous (fun b : Bool × Bool => b.1 && b.2) :=
    continuous_of_discreteTopology
  have hp : Continuous (fun a : X × X => (a.2 (L.pos (i,some T)),T a.1)) :=
    ((continuous_apply (L.pos (i,some T))).comp continuous_snd).prodMk
      (T.continuous.comp continuous_fst)
  exact and_cont.comp hp

theorem history_agree {n : ℕ} {u v : X} (h : Agree n u v) (z : X) :
    Agree n (L.history z u) (L.history z v) := by
  intro m hm
  by_cases he : m ∈ range L.pos
  · obtain ⟨s,rfl⟩ := he
    simp only [history,put_pos,h _ hm]
  simp only [history,L.put_off _ he]

theorem code_history {V : Tests} {x : Z} {z : X} (h : answers V z = x.2) :
    L.history z (L.code V x).1 = (L.code V x).2 := by
  apply congrArg L.put
  funext s
  rcases s with ⟨i,_|T⟩
  · simp [tailBits]
  · by_cases he : T = V i
    · subst T
      simp only [code,put_pos,headBits,tailBits,decide_true,Bool.true_and,↓reduceIte]
      exact congrFun h i
    simp [code,headBits,tailBits,he]

end Layout
end
end InfinitaryCombinatorics.Formalizations.CHBracket
