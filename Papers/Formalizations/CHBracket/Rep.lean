import Formalizations.CHBracket.LocalConditions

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

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]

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

variable [M.Prepared]

omit [M.Prepared] in
theorem representative_on (p : Iter M.W) (a : ℕ → M.W) (h : Controls p (range a)) :
    ∃ (r : P κ) (s : ℕ → Stage κ),
      M.Represents p (fun i => relocate r s (M.component i ∘ a)) := by
  let t (i) := M.component i ∘ a
  have ct := countable_range a
  obtain ⟨j,l⟩ := (M.component_place ct).exists
  obtain ⟨r,u⟩ := l.move h
  let d := Function.invFunOn (M.component j) (range a)
  have inv : LeftInvOn d (M.component j) (range a) := l.inj.leftInvOn_invFunOn
  let v (i) := relocate r (t j) (t i)
  refine ⟨r,t j,range a,ct,(M.component_place ct).mono fun i k => ?_⟩
  obtain ⟨q,m⟩ := k.move h
  have eq : v i = q := by
    apply transported
    refine ⟨M.component i ∘ d,?_,fun n => congrArg (M.component i) (inv (mem_range_self n))⟩
    rw [show range (t j) = M.component j '' range a from range_comp _ _]
    apply (u.reverse inv).compose
    rwa [← image_comp,inv.eqOn.image_eq,image_id]
  change Moves p (v i) (range a) (M.component i)
  rwa [eq]

theorem has_family (p : Iter M.W) : ∃ v, M.Good v ∧ M.Represents p v := by
  obtain ⟨r,s,h⟩ := M.representative_on p (listOf p) (recorded p)
  exact ⟨_,Prepared.movePlan r s (fun n i => M.component i (listOf p n))
    (fun _ => M.component_good _),h⟩

def listedAt (f : Stage κ → Iter (Stage κ)) (good : M.Good f) (n : ℕ) : M.W :=
  M.form (fun i => listOf (f i) n) ((Prepared.stage _).mp (Prepared.lists n good))

theorem up_control (f : Stage κ → Iter (Stage κ)) (good : M.Good f) :
    ∃ p, Controls p (range (M.listedAt f good)) ∧ M.Represents p f := by
  let a (i) := listOf (f i)
  have mem (n) : (fun i => a i n) ∈ M.S :=
    (Prepared.stage _).mp (Prepared.lists n good)
  let b (n : ℕ) := M.form _ (mem n)
  obtain ⟨d,desc⟩ := M.constant M.description_small (Prepared.descriptions good)
  have rows : ∀ᶠ i in M.U, ∀ n, M.component i (b n) = a i n :=
    M.all_countable (fun n => M.proj_form _ (mem n))
  have zero : ⊥ ∈ range b := by
    obtain ⟨n,hn⟩ := M.one (P := fun n i => a i n = ⊥)
      (fun n => M.same (g := fun _ => ⊥) (mem n) (M.const_mem _))
      (Eventually.of_forall fun i => (recorded (f i)).zero)
    exact ⟨n,(M.form_eq (b := M.const_mem ⊥)).mpr hn⟩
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
  refine ⟨p,rev.src,range b,countable_range _,(desc.and rows).mono fun i h => ?_⟩
  have step : Moves (f j) (f i) (range (a j)) (M.component i ∘ e) :=
    same_description (recorded _) (recorded _) (dj.trans h.1.symm) (fun n => by
      change M.component i (e (a j n)) = a i n
      rw [back,h.2])
  rw [← seteq] at step
  exact (rev.compose step).congr (fun _ hu => congrArg (M.component i) (inv hu))

theorem has_up (f : Stage κ → Iter (Stage κ)) (good : M.Good f) :
    ∃ p, M.Represents p f := by
  obtain ⟨p,_,h⟩ := M.up_control f good
  exact ⟨p,h⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
