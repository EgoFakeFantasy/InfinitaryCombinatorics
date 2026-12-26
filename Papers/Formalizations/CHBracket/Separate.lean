import Formalizations.CHBracket.Assemble

/-!
# Decomposing any condition at the ultrapower cut

Both component collapse functions retain their original domains.
Old outputs and payments are independent of the chosen tail address.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

omit [LinearOrder Λ] in
theorem slots_inj {Γ : Type} {e : Λ → Γ} (h : Function.Injective e) :
    Function.Injective (slots e) :=
  fun _ _ eq => Prod.ext (h (congrArg Prod.fst eq)) (congrArg (Prod.snd (α := Γ)) eq)

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

variable (p : Iter M.W)

def headChart (x : A (Stage κ)) := M.pre (p.f (M.weave x default))
def tailChart (x : A (Stage κ)) (y : A M.Later) := M.post (p.f (M.weave x y))

theorem heads (x y) : M.pre (p.f (M.weave x y)) = M.headChart p x := by
  funext i
  apply p.chart.apply (i := M.diag i)
  rw [M.same_old,pre_weave,pre_weave]
  exact fun _ _ => rfl

theorem head_chart : ChartMap (M.headChart p) where
  cont := M.pre_cont.comp (p.chart.cont.comp (M.weave_cont continuous_id continuous_const))
  atCut := by
    intro x y i
    rw [headChart,headChart,← M.same_old,p.chart.atCut,M.same_old,pre_weave,pre_weave]
  lip := by
    intro x y i n e h
    apply p.chart.lip (i := M.diag i)
    · rwa [M.prev_old,pre_weave,pre_weave]
    rwa [weave_old,weave_old]

theorem tail_chart (x) : ChartMap (M.tailChart p x) where
  cont := M.post_cont.comp (p.chart.cont.comp (M.weave_cont continuous_const continuous_id))
  atCut := by
    intro y z i
    have h := p.chart.atCut (x := M.weave x y) (y := M.weave x z) (i := i.val)
    simpa only [M.same_new,heads,pre_weave,post_weave,true_and,tailChart] using h
  lip := by
    intro y z i n e h
    apply p.chart.lip (i := i.val)
    · rw [M.prev_new,pre_weave,pre_weave,post_weave,post_weave]
      exact ⟨rfl,e⟩
    rwa [weave_new,weave_new]

def down (i : Stage κ) (b : Chip (M.diag i)) : Chip i :=
  let h := (M.before_iff b.val).mp (b.below.trans_lt (M.before i))
  ⟨h.choose,M.diag_le.mp (h.choose_spec.le.trans b.below)⟩

omit [OrderBot (Stage κ)] in
theorem diag_down (i : Stage κ) (b : Chip (M.diag i)) : M.diag (M.down i b).val = b.val :=
  ((M.before_iff b.val).mp (b.below.trans_lt (M.before i))).choose_spec

def ground (p : Iter M.W) : Iter (Stage κ) where
  supp := M.diag ⁻¹' p.supp
  small := p.small.preimage M.diag_inj
  bounded _ _ := WithTop.coe_lt_top _
  f := M.headChart p
  chart := M.head_chart p
  fixed i h x := (p.fixed (M.diag i) h _).trans (M.weave_old _ _ _)
  dom := slots M.diag ⁻¹' p.dom
  count := p.count.preimage (slots_inj M.diag_inj)
  active a e := p.active (slots M.diag a) e
  pay i ν x := M.down i (p.pay (M.diag i) ν (M.weave x default))
  unused i ν h x := by
    rw [p.unused _ _ h]
    apply Chip.ext
    exact M.diag_inj (M.diag_down _ _)
  early i ν x y h := congrArg (M.down _) (p.early _ _ _ _ (by
    rwa [M.same_old,pre_weave,pre_weave]))
  flat i ν x :=
    ((p.flat _ _).comp (M.weave_cont continuous_id continuous_const) x).mono
      fun _ e => congrArg (M.down _) e

def slicePlan (x : A (Stage κ)) : Full M.Pay where
  supp := Subtype.val ⁻¹' p.supp
  small := p.small.preimage Subtype.val_injective
  bounded _ _ := WithTop.coe_lt_top _
  f := M.tailChart p x
  chart := M.tail_chart p x
  fixed i h y := (p.fixed i.val h _).trans (M.weave_new _ _ _)
  dom := slots Subtype.val ⁻¹' p.dom
  count := p.count.preimage (slots_inj Subtype.val_injective)
  active a e := p.active (slots Subtype.val a) e
  pay i ν y := p.pay i.val ν (M.weave x y)
  unused i ν h _ := p.unused _ _ h _
  early i ν y z h := p.early _ _ _ _ (by
    rw [M.same_new,pre_weave,pre_weave,post_weave,post_weave]; exact ⟨rfl,h⟩)
  flat i ν := (p.flat _ _).comp (M.weave_cont continuous_const continuous_id)

def separate : M.Star where
  base := M.ground p
  tail := M.slicePlan p
  supp _ _ := rfl
  dom _ _ := rfl
  cont := M.post_cont.comp (p.chart.cont.comp (M.weave_cont continuous_fst continuous_snd))
  flat _ _ := (p.flat _ _).comp (M.weave_cont continuous_fst continuous_snd)

theorem separated : M.Link (M.separate p) p where
  old _ := Iff.rfl
  later _ _ := Iff.rfl
  oldDom _ _ := Iff.rfl
  laterDom _ _ _ := Iff.rfl
  output x y := by
    change _ = M.weave (M.headChart p x) (M.post (p.f (M.weave x y)))
    rw [← M.heads p x y,weave_parts]
  oldPay i ν x y := by
    have h : Same (M.diag i) (M.weave x y) (M.weave x default) := by
      rw [M.same_old,pre_weave,pre_weave]
      exact fun _ _ => rfl
    rw [p.early _ _ _ _ h]
    exact (M.diag_down _ _).symm
  laterPay _ _ _ _ := rfl

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
