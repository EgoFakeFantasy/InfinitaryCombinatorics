import Formalizations.CHBracket.Palette
import InfinitaryCombinatorics.Forcing.Boolean.Soundness

/-!
# Reading real-valued names at Boolean points

A predicate determines the join of the events on which it holds at
every point. For a closed constraint on finitely many real names,
every point of this join still satisfies the constraint. We never
assume a point preserves countably infinite joins.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

open Forcing.Boolean
variable {B : Type} [CompleteBooleanAlgebra B]

def solid (P : Point B → Prop) : B := ⨆ b : B, ⨆ _ : ∀ o : Point B, o.holds b → P o, b

theorem solid_le {P : Point B → Prop} {b : B} (h : ∀ o, P o → o.holds b) : solid P ≤ b :=
  iSup_le fun _ => iSup_le fun k => le_of_points fun o l => h o (k o l)

theorem le_solid {P : Point B → Prop} {b : B} (h : ∀ o : Point B, o.holds b → P o) :
    b ≤ solid P := le_iSup_of_le b (le_iSup_of_le h le_rfl)

theorem solid_mono {P Q : Point B → Prop} (h : ∀ o, P o → Q o) : solid P ≤ solid Q :=
  iSup_le fun _ => iSup_le fun k => le_solid fun o l => h o (k o l)

theorem solid_sound {P : Point B → Prop} {o : Point B} (h : o.holds (solid P))
    (closed : ¬ P o → ∃ b : B, o.holds b ∧ ∀ u : Point B, u.holds b → ¬ P u) : P o := by
  by_contra no
  obtain ⟨b,e,k⟩ := closed no
  have c : solid P ≤ bᶜ := solid_le fun u p => (u.compl _).mpr fun h => k u h p
  exact (o.compl _).mp (o.mono h c) e

abbrev Bits (B : Type) := ℕ → B
abbrev Signal (B : Type) := Bits B × Bits B

def realAt (v : Bits B) (o : Point B) : X := fun n => decide (o.holds (v n))
def pointAt (v : Signal B) (o : Point B) : Z := (realAt v.1 o,realAt v.2 o)

def digit (b : B) (e : Bool) := if e then b else bᶜ

theorem digit_iff (v : Bits B) (o : Point B) (i : ℕ) (e : Bool) :
    o.holds (digit (v i) e) ↔ realAt v o i = e := by cases e <;> simp [digit,realAt]

theorem pin_real (v : Bits B) (o : Point B) (n : ℕ) :
    ∃ b : B, o.holds b ∧ ∀ u : Point B, u.holds b → Agree n (realAt v o) (realAt v u) := by
  induction n with
  | zero => exact ⟨⊤,o.top,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨b,h,k⟩ := ih
    let e := realAt v o n
    refine ⟨b ⊓ digit (v n) e,(o.inf _ _).mpr ⟨h,(digit_iff v o n e).mpr rfl⟩,
      fun u le i l => ?_⟩
    obtain ⟨a,c⟩ := (u.inf _ _).mp le
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
    · exact ((digit_iff v u _ e).mp c).symm
    exact k u a i lt

theorem pin_point (v : Signal B) (o : Point B) (n : ℕ) :
    ∃ b : B, o.holds b ∧ ∀ u : Point B, u.holds b → Close n (pointAt v o) (pointAt v u) := by
  obtain ⟨b,h,k⟩ := pin_real v.1 o n
  obtain ⟨c,g,l⟩ := pin_real v.2 o n
  exact ⟨b ⊓ c,(o.inf _ _).mpr ⟨h,g⟩,fun u e =>
    ⟨k _ ((u.inf _ _).mp e).1,l _ ((u.inf _ _).mp e).2⟩⟩

def nearZ (v : Signal B) (a : Z) (n : ℕ) := solid fun o => Close n a (pointAt v o)
def nearX (v : Bits B) (a : X) (n : ℕ) := solid fun o => Agree n a (realAt v o)

theorem nearZ_iff (v : Signal B) (a : Z) (n : ℕ) (o : Point B) :
    o.holds (nearZ v a n) ↔ Close n a (pointAt v o) := by
  obtain ⟨b,h,k⟩ := pin_point v o n
  exact ⟨fun e => solid_sound e fun bad =>
    ⟨b,h,fun u l c => bad (c.trans (k u l).symm)⟩,
    fun c => o.mono h (le_solid fun u l => c.trans (k u l))⟩

theorem nearX_iff (v : Bits B) (a : X) (n : ℕ) (o : Point B) :
    o.holds (nearX v a n) ↔ Agree n a (realAt v o) := by
  obtain ⟨b,h,k⟩ := pin_real v o n
  exact ⟨fun e => solid_sound e fun bad =>
    ⟨b,h,fun u l c => bad (c.trans (k u l).symm)⟩,
    fun c => o.mono h (le_solid fun u l => c.trans (k u l))⟩

def within (v : Signal B) (F : Set Z) := solid fun o => pointAt v o ∈ F

theorem within_sound {v : Signal B} {F : Set Z} (cl : IsClosed F)
    {o : Point B} (h : o.holds (within v F)) : pointAt v o ∈ F := by
  apply solid_sound h
  intro bad
  obtain ⟨n,u⟩ := Close.inside (cl.isOpen_compl.mem_nhds bad)
  obtain ⟨b,hb,k⟩ := pin_point v o n
  exact ⟨b,hb,fun t l => u _ (k t l)⟩

def meetsGraph (v : Signal B) (r : Bits B) (F : Set (X × Z)) :=
  solid fun o => (realAt r o, pointAt v o) ∈ F

theorem graph_sound {v : Signal B} {r : Bits B} {F : Set (X × Z)} (cl : IsClosed F)
    {o : Point B} (h : o.holds (meetsGraph v r F)) : (realAt r o, pointAt v o) ∈ F := by
  apply solid_sound h
  intro bad
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp (cl.isOpen_compl.mem_nhds bad)
  obtain ⟨n,u⟩ := Close.inside hV
  obtain ⟨m,w⟩ := Agree.inside hU
  obtain ⟨b,hb,k⟩ := pin_point v o n
  obtain ⟨c,hc,j⟩ := pin_real r o m
  exact ⟨b ⊓ c,(o.inf _ _).mpr ⟨hb,hc⟩,fun t l =>
    sub ⟨w _ (j t ((t.inf _ _).mp l).2),u _ (k t ((t.inf _ _).mp l).1)⟩⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
