import Formalizations.CHBracket.Description

/-!
# Countable support commutes with the ultrapower

Each family of conditions has a common template on a measure-one
set. Conversely any condition on the longer order is transported
down at almost every index. We record both directions for the actual
preorder, including the payments, before passing to completions.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

theorem component_place {S : Set M.W} (ct : S.Countable) :
    ∀ᶠ i in M.U, Place S (M.component i) := by
  have : Countable S := ct.to_subtype
  have ok := M.all_countable (fun a : S =>
    M.all_countable (fun b : S => M.proj_compare a.val b.val))
  exact ((M.proj_diag ⊥).and ok).mono fun _ h => ⟨h.1,fun a ha b hb => h.2 ⟨a,ha⟩ ⟨b,hb⟩⟩

def Represents (p : Iter M.W) (f : Stage κ → Iter (Stage κ)) : Prop :=
  ∃ S : Set M.W, S.Countable ∧ ∀ᶠ i in M.U, Moves p (f i) S (M.component i)

variable {M} {p q : Iter M.W} {f g : Stage κ → Iter (Stage κ)}

theorem Represents.congr (r : M.Represents p f) (e : f =ᶠ[M.U] g) : M.Represents p g := by
  obtain ⟨S,ct,ok⟩ := r
  exact ⟨S,ct,(ok.and e).mono fun i h => h.2 ▸ h.1⟩

theorem Represents.both (a : M.Represents p f) (b : M.Represents q g) :
    ∀ᶠ i in M.U, ∃ S, Moves p (f i) S (M.component i) ∧ Moves q (g i) S (M.component i) := by
  obtain ⟨S,cs,s⟩ := a
  obtain ⟨T,ct,t⟩ := b
  exact ((s.and t).and (M.component_place (cs.union ct))).mono fun _ h =>
    ⟨_,h.1.1.enlarge subset_union_left h.2,h.1.2.enlarge subset_union_right h.2⟩

theorem Represents.order (a : M.Represents p f) (b : M.Represents q g) :
    p ≤ q ↔ ∀ᶠ i in M.U, f i ≤ g i := by
  constructor
  · exact fun l => (a.both b).mono fun _ ⟨_,x,y⟩ => x.monotone y l
  intro h
  obtain ⟨_,⟨_,x,y⟩,le⟩ := ((a.both b).and h).exists
  exact (x.le_iff y).mp le

theorem Represents.unique (a : M.Represents p f) (b : M.Represents p g) :
    f =ᶠ[M.U] g := (a.both b).mono fun _ ⟨_,x,y⟩ => x.unique y

theorem Represents.identical (a : M.Represents p f) (b : M.Represents q f) : p = q := by
  obtain ⟨_,_,x,y⟩ := (a.both b).exists
  exact (x.reverse x.into.inj.leftInvOn_invFunOn).unique (y.reverse x.into.inj.leftInvOn_invFunOn)

variable (M)

theorem has_family (p : Iter M.W) : ∃ v, M.Represents p v := by
  obtain ⟨S,ct,h⟩ := Controls.exists_countable p
  let v (i) := if l : Place S (M.component i) then (l.move h).choose else ⊤
  refine ⟨v,S,ct,(M.component_place ct).mono fun i l => ?_⟩
  simp only [v,dite_eq_left l]
  exact (l.move h).choose_spec

theorem has_up (f : Stage κ → Iter (Stage κ)) : ∃ p, M.Represents p f := by
  let a (i) := listOf (f i)
  let b (n : ℕ) := M.form (fun i => a i n)
  obtain ⟨d,desc⟩ := M.constant M.description_small (fun i => describe (f i) (a i))
  have rows : ∀ᶠ i in M.U, ∀ n, M.component i (b n) = a i n :=
    M.all_countable (fun n => M.proj_form (fun i => a i n))
  have zero : ⊥ ∈ range b := by
    obtain ⟨n,hn⟩ := M.one (mk_nat.trans_lt M.unc) (P := fun n i => a i n = ⊥)
      (Eventually.of_forall fun i => (recorded (f i)).zero)
    exact ⟨n,M.form_eq.mpr hn⟩
  obtain ⟨j,⟨dj,rj⟩,l⟩ := ((desc.and rows).and (M.component_place (countable_range b))).exists
  let e := Function.invFunOn (M.component j) (range b)
  have inv : LeftInvOn e (M.component j) (range b) := l.inj.leftInvOn_invFunOn
  have back (n) : e (a j n) = b n := by rw [← rj]; exact inv (mem_range_self _)
  have eq : e '' range (a j) = range b := by
    rw [← range_comp,show e ∘ a j = b from funext back]
  have place : Place (range (a j)) e := by
    refine ⟨(congrArg e l.zero.symm).trans (inv zero),?_⟩
    rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
    rw [back,back,← l.lt _ (mem_range_self n) _ (mem_range_self m),rj,rj]
  obtain ⟨p,mp⟩ := place.move (recorded (f j))
  have pinv : LeftInvOn (M.component j) e (range (a j)) := by
    rintro _ ⟨n,rfl⟩
    rw [back,rj]
  have rev : Moves p (f j) (range b) (M.component j) := eq ▸ mp.reverse pinv
  have seteq : M.component j '' range b = range (a j) := by
    rw [← range_comp,show M.component j ∘ b = a j from funext rj]
  refine ⟨p,range b,countable_range _,(desc.and rows).mono fun i h => ?_⟩
  have step : Moves (f j) (f i) (range (a j)) (M.component i ∘ e) :=
    same_description (recorded _) (recorded _) (dj.trans h.1.symm) (fun n => by
      change M.component i (e (a j n)) = a i n
      rw [back,h.2])
  rw [← seteq] at step
  exact (rev.compose step).congr (fun _ hu => congrArg (M.component i) (inv hu))

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
