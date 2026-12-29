import InfinitaryCombinatorics.MAD.HistoryReports

/-!
# Legal histories and locally determined questions

A message contains a question label and an answer in the space of
that particular question. Local determination is tested only against
legal histories. The countable determining set can vary with both the
stage and the entire history.
-/

namespace InfinitaryCombinatorics.MADTheory.History
open Set
universe u
variable {k : Kind} {Q : Type u}

structure Protocol (D : Q → Test k) (I : Type) [LinearOrder I] where
  ask : ∀ i : I, (Iio i → Message D) → Q

namespace Protocol
variable {D : Q → Test k} {I : Type} [LinearOrder I] (P : Protocol D I)

def LegalBefore (i : I) (h : Iio i → Message D) : Prop :=
  ∀ j : Iio i, (h j).1 =
    P.ask j.val (fun b => h ⟨b.val,lt_trans b.property j.property⟩)

def CountableHistory : Prop :=
  ∀ (i : I) (h : Iio i → Message D), P.LegalBefore i h →
    ∃ T : Set (Iio i), T.Countable ∧ ∀ g : Iio i → Message D,
      P.LegalBefore i g → EqOn h g T → P.ask i h = P.ask i g

theorem countableHistory_of_countable_initial (count : ∀ i : I, (Iio i).Countable) :
    P.CountableHistory := by
  intro i h _
  let : Countable (Iio i) := (count i).to_subtype
  refine ⟨univ,countable_univ,fun g _ eq => congrArg (P.ask i) ?_⟩
  exact funext fun j => eq (mem_univ j)

def Solves (S : Set ℕ) (h : I → Message D) : Prop :=
  ∀ i, (h i).1 = P.ask i (fun j => h j.val) ∧ (D (h i).1).limits S (h i).2

section Run

variable [WellFoundedLT I]

/-- Start with a total candidate transcript. The default answer is used
only to define it before proving convergence of the requested sequences. -/
noncomputable def play (S : Set ℕ) : I → Message D :=
  wellFounded_lt.fix fun i prev =>
    let q := P.ask i (fun j => prev j.val j.property)
    ⟨q,(D q).answer S⟩

theorem play_eq (S : Set ℕ) (i : I) :
    P.play S i =
      let q := P.ask i (fun j => P.play S j.val)
      (⟨q,(D q).answer S⟩ : Message D) := by
  unfold play
  exact WellFounded.fix_eq _ _ _

theorem legal_play (S : Set ℕ) (i : I) :
    (P.play S i).1 = P.ask i (fun j => P.play S j.val) :=
  congrArg Sigma.fst (P.play_eq S i)

theorem legal_before_play (S : Set ℕ) (i : I) :
    P.LegalBefore i (fun j => P.play S j.val) :=
  fun j => P.legal_play S j.val

end Run

section Decision

variable {A : Type} (i : I) (stage : A → Iio i) (r : A → Option (Message D))

/-- Every nonempty report agrees with the specified history. -/
def Matches (h : Iio i → Message D) : Prop :=
  ∀ a, r a = none ∨ r a = some (h (stage a))

/-- Inconsistent reports and genuine ambiguity both give silence. -/
def Determines (q : Q) : Prop :=
  (∃ h, P.LegalBefore i h ∧ Matches i stage r h) ∧
  ∀ h, P.LegalBefore i h → Matches i stage r h → P.ask i h = q

noncomputable def resolve : Option Q := by
  classical
  exact if e : ∃ q, P.Determines i stage r q then some e.choose else none

theorem resolve_sound {h : Iio i → Message D} (legal : P.LegalBefore i h)
    (agreeH : Matches i stage r h) :
    P.resolve i stage r = none ∨ P.resolve i stage r = some (P.ask i h) := by
  classical
  by_cases e : ∃ q, P.Determines i stage r q
  · right
    rw [resolve,dite_eq_left e]
    exact congrArg some (e.choose_spec.2 h legal agreeH).symm
  exact Or.inl (by rw [resolve,dite_eq_right e])

theorem resolve_of_cover {h : Iio i → Message D} (legal : P.LegalBefore i h)
    (agreeH : Matches i stage r h) {T : Set (Iio i)}
    (decisive : ∀ g, P.LegalBefore i g → EqOn h g T → P.ask i h = P.ask i g)
    (cover : ∀ j ∈ T, ∃ a, stage a = j ∧ r a = some (h j)) :
    P.resolve i stage r = some (P.ask i h) := by
  classical
  have e : ∃ q, P.Determines i stage r q := by
    refine ⟨P.ask i h,⟨h,legal,agreeH⟩,fun g hg agree => (decisive g hg ?_).symm⟩
    intro j hj
    obtain ⟨a,rfl,msg⟩ := cover j hj
    rcases agree a with idle | same
    · rw [msg] at idle
      contradiction
    exact Option.some.inj (msg.symm.trans same)
  rw [resolve,dite_eq_left e]
  exact congrArg some (e.choose_spec.2 h legal agreeH).symm

end Decision
end Protocol
end InfinitaryCombinatorics.MADTheory.History
