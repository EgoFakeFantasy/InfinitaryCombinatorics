import Formalizations.UniversalNull.BoundedReading

/-! Local equality of names and substitution in null tests. All
formulas here use Boolean values of the actual algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {a b : ℕ → Q} {v : Q} {μ : Measure Bits}

theorem le_sameBits : v ≤ sameBits a b ↔ ∀ n, v ⊓ a n = v ⊓ b n := by
  constructor
  · intro h n
    have l := h.trans (iInf_le _ n)
    have e := (inf_eq_left.mpr l).symm
    change v = v ⊓ (a n ⊓ b n ⊔ (a n)ᶜ ⊓ (b n)ᶜ) at e
    rw [e,inf_assoc,inf_assoc v,inf_sup_right,inf_sup_right,
      inf_right_comm (a n)ᶜ,compl_inf_eq_bot,bot_inf_eq,sup_bot_eq,
      inf_assoc (a n)ᶜ,compl_inf_eq_bot,inf_bot_eq,sup_bot_eq,
      inf_right_comm (a n),inf_idem,inf_assoc,inf_idem]
  intro h
  refine le_iInf fun n => ?_
  apply le_trans (le_of_eq (sup_inf_inf_compl (x := v) (y := a n)).symm)
  apply sup_le_sup
  · exact le_inf inf_le_right ((h n).le.trans inf_le_right)
  exact le_inf inf_le_right ((agree_compl (h n)).le.trans inf_le_right)

theorem sameBits_refl (a : ℕ → Q) : sameBits a a = ⊤ :=
  top_unique (le_sameBits.mpr fun _ => rfl)

theorem sameBits_map (i : CompleteLatticeHom Q R) (a b : ℕ → Q) :
    i (sameBits a b) = sameBits (i ∘ a) (i ∘ b) := by
  simp only [sameBits,_root_.map_iInf,SupHomClass.map_sup,InfHomClass.map_inf,
    map_compl',Function.comp_apply]

theorem sameBits_equalReal (x : ℕ → Q) (l r : CompleteLatticeHom Q R) :
    sameBits (l ∘ x) (r ∘ x) = equalReal x l r := by
  simp only [sameBits,equalReal,Function.comp_apply,map_compl']

theorem pointName_agree (d : ∀ n, v ⊓ a n = v ⊓ b n) {z : Point Q} (h : z v) :
    pointName a z = pointName b z := by
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [pointName_bit,pointName_bit]
  have e := congrArg z (d n)
  rw [InfHomClass.map_inf,InfHomClass.map_inf] at e
  exact ⟨fun k => (show z v ∧ z (b n) from Eq.mp e ⟨h,k⟩).2,
    fun k => (show z v ∧ z (a n) from Eq.mpr e ⟨h,k⟩).2⟩

theorem inWindow_agree (d : ∀ n, v ⊓ a n = v ⊓ b n) (V : Window) :
    v ⊓ inWindow a V = v ⊓ inWindow b V := by
  have e : traceSet (v ⊓ inWindow a V) = traceSet (v ⊓ inWindow b V) := by
    rw [trace_inf,trace_inf,trace_window,trace_window]
    ext z
    exact and_congr_right fun h => by rw [mem_preimage,mem_preimage,pointName_agree d h]
  exact le_antisymm ((trace_le _ _).mp e.le) ((trace_le _ _).mp e.ge)

theorem inNull_agree (d : ∀ n, v ⊓ a n = v ⊓ b n) (c : Digits Q) :
    v ⊓ inNull μ c a = v ⊓ inNull μ c b := by
  simp only [inNull,windowHit,inf_iInf,inf_iSup_eq,← inf_assoc,
    inf_right_comm v (c.val _ _),inWindow_agree d]

theorem WindowBound.limsup_agree (u : WindowBound Q) (d : ∀ n, v ⊓ a n = v ⊓ b n)
    (c : Digits Q) : v ⊓ u.limsup c a = v ⊓ u.limsup c b := by
  simp only [limsup,hit,inf_iInf,inf_iSup_eq]
  apply iInf_congr
  intro l
  exact iSup_congr fun j => iSup_congr fun _ => iSup_congr fun n => by
    rw [inf_left_comm v _ (inWindow a _),inf_left_comm v _ (inWindow b _),inWindow_agree d]

theorem NullHull.belongs_agree (d : ∀ n, v ⊓ a n = v ⊓ b n) (H : NullHull μ Q) :
    v ⊓ H.belongs a = v ⊓ H.belongs b := by
  simp only [belongs,approx,inf_iInf,inf_iSup_eq,← inf_assoc,
    inf_right_comm v (H.val _ _ _),inWindow_agree d]

def combineBits (v : Q) (a b : ℕ → Q) : ℕ → Q :=
  fun n => (v ⊓ a n) ⊔ (vᶜ ⊓ b n)

theorem combineBits_yes (v : Q) (a b : ℕ → Q) (n : ℕ) :
    v ⊓ combineBits v a b n = v ⊓ a n := by
  rw [combineBits,inf_sup_left,← inf_assoc,inf_idem,← inf_assoc,inf_compl_eq_bot,
    bot_inf_eq,sup_bot_eq]

theorem combineBits_no (v : Q) (a b : ℕ → Q) (n : ℕ) :
    vᶜ ⊓ combineBits v a b n = vᶜ ⊓ b n := by
  rw [combineBits,inf_sup_left,← inf_assoc,compl_inf_eq_bot,bot_inf_eq,
    bot_sup_eq,← inf_assoc,inf_idem]

theorem combineBits_map (i : CompleteLatticeHom Q R) (v : Q) (a b : ℕ → Q) :
    i ∘ combineBits v a b = combineBits (i v) (i ∘ a) (i ∘ b) := by
  funext n
  simp only [combineBits,Function.comp_apply,SupHomClass.map_sup,InfHomClass.map_inf,
    map_compl']


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
