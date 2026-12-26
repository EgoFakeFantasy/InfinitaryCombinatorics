import MorassTwoMixed

/-! # Agreement at an upper coordinate in any model of ZF

The induction is on the model's ordinals. At the common coordinate
the two embeddings agree on the entire row, including incoming arrows.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ Embedding_d.below (p : Embedding_d D a b f) (h : Le_d j a) (l : Le_d i j)
    (m : Level_d f i x) (n : Level_d f j y) : Le_d x y := by
  rcases l with rfl|ij
  · exact .inl (p.level_eq h m n)
  exact .inr (p.2.1.2.1 _ _ _ _ ij h m n)

theoremₛ Embedding_d.cut (p : Embedding_d D a b f) (o : M.IsOrdinal a)
    (h : Le_d x a) (e : Level_d f x y) : Embedding_d D x y f := by
  refine ⟨⟨?_,fun _ _ _ l => p.fn.2.1 _ _ _ (l.trans h o),
    fun _ _ _ _ _ l => p.fn.2.2 _ _ _ _ _ (l.trans h o)⟩,
    ⟨e,fun _ _ _ _ m l => p.2.1.2.1 _ _ _ _ m (l.trans h o),
    fun _ _ _ _ _ l => p.2.1.2.2.1 _ _ _ _ _ (l.trans h o),
    fun _ _ _ _ m => p.2.1.2.2.2 _ _ _ _ (h.below o m)⟩,
    fun _ _ _ _ _ _ _ _ _ l => p.2.2.1 _ _ _ _ _ _ _ _ _ (l.trans h o),
    fun _ _ _ _ _ _ _ _ l => p.2.2.2 _ _ _ _ _ _ _ _ (l.trans h o)⟩
  intro i ix
  obtain ⟨j,_,m,t⟩ := p.fn.level (ix.trans h o)
  exact ⟨j,p.below h ix m e,m,t⟩

theoremₛ Embedding_d.injective (p : Embedding_d D a b f) (Z : M.Models ZF)
    (o : M.IsOrdinal a) (m : M.mem x a) (n : M.mem y a)
    (e : Level_d f x z) (t : Level_d f y z) : x = y := by
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z) z
  rcases o.compare_eq_l Z.1 m n with eq|l|r
  · exact eq
  · exact (ir (p.2.1.2.1 _ _ _ _ l (.inr n) e t)).elim
  exact (ir (p.2.1.2.1 _ _ _ _ r (.inr m) t e)).elim

namespace Equal_d

theoremₛ restrict (h : Equal_d D a f g) (o : M.IsOrdinal a) (m : Le_d x a) :
    Equal_d D x f g :=
  ⟨fun _ _ l => h.1 _ _ (l.trans m o),fun _ _ _ l => h.2.1 _ _ _ (l.trans m o),
    fun _ _ _ _ l => h.2.2 _ _ _ _ (l.trans m o)⟩

theoremₛ trans (h : Equal_d D a f g) (m : Equal_d D a g t) : Equal_d D a f t :=
  ⟨fun _ _ l e => m.1 _ _ l (h.1 _ _ l e),
   fun _ _ _ l p e => m.2.1 _ _ _ l p (h.2.1 _ _ _ l p e),
   fun _ _ _ _ l p e => m.2.2 _ _ _ _ l p (h.2.2 _ _ _ _ l p e)⟩

theoremₛ symm (h : Equal_d D a f g) (p : Embedding_d D a b f)
    (q : Embedding_d D a c g) (o : M.IsOrdinal a) : Equal_d D a g f := by
  refine ⟨?_,?_,?_⟩
  · intro i j l e
    obtain ⟨v,_,m,_⟩ := p.fn.level l
    exact q.level_eq l (h.1 _ _ l m) e ▸ m
  · intro i x y l m e
    obtain ⟨v,_,d,_⟩ := p.fn.level l
    obtain ⟨_,_,n,_⟩ := p.fn.point l d m
    exact q.point_eq l m (h.2.1 _ _ _ l m n) e ▸ n
  intro i j r t l m e
  have ia : Le_d i a := .inr (l.below o m.1)
  obtain ⟨_,_,u,_⟩ := p.fn.level ia
  obtain ⟨_,_,v,_⟩ := p.fn.level l
  obtain ⟨_,_,d,_⟩ := p.fn.image l u v m
  exact q.image_eq l m (h.1 _ _ ia u) (h.1 _ _ l v) (h.2.2 _ _ _ _ l m d) e ▸ d

theoremₛ fixed (h : Equal_d D a f g) (o : M.IsOrdinal a)
    (m : M.mem c a) (r : FixedBelow_d D c f) : FixedBelow_d D c g :=
  ⟨fun _ l => h.1 _ _ (.inr (o.transitive _ m _ l)) (r.1 _ l),
    fun _ l _ v => h.2.1 _ _ _ (.inr (o.transitive _ m _ l)) v (r.2.1 _ l _ v),
    fun _ l _ _ v => h.2.2 _ _ _ _ (.inr (o.transitive _ m _ l)) v (r.2.2 _ l _ _ v)⟩

end Equal_d

theoremₛ FixedBelow_d.compare (h : FixedBelow_d D c f) (t : FixedBelow_d D d g)
    (p : Embedding_d D a b f) (oc : M.IsOrdinal c) (od : M.IsOrdinal d)
    (oa : M.IsOrdinal a) (xa : M.mem x a) (m : M.mem x c) (n : M.mem x d) :
    Equal_d D x f g := by
  have below {i y} (l : Le_d i x) (w : M.IsOrdinal y) (z : M.mem x y) : M.mem i y :=
    l.elim (fun e => e.symm ▸ z) (w.transitive _ z _)
  have ia {i} (l : Le_d i x) : Le_d i a :=
    .inr (below l oa xa)
  refine ⟨?_,?_,?_⟩
  · intro i j l e
    exact p.level_eq (ia l) (h.1 _ (below l oc m)) e ▸ t.1 _ (below l od n)
  · intro i u v l lab e
    exact p.point_eq (ia l) lab (h.2.1 _ (below l oc m) _ lab) e ▸ t.2.1 _ (below l od n) _ lab
  intro i j r s l leg e
  have lo : Le_d i x := .inr (l.below (oa.mem xa) leg.1)
  exact p.image_eq (ia l) leg (h.1 _ (below lo oc m)) (h.1 _ (below l oc m))
    (h.2.2 _ (below l oc m) _ _ leg) e ▸ t.2.2 _ (below l od n) _ _ leg

theoremₛ Amalgamation_d.agree (j : Amalgamation_d D U i k a b)
    (Z : M.Models ZF) (row : Transition_d D U k b) (cell : Cell_d U i a A)
    (o : M.IsOrdinal a) (p : Leg_d U i k f) (q : Leg_d U i k g)
    (l : M.mem x a) (r : M.mem y a) (s : Level_d f x z) (t : Level_d g y z) :
    x = y ∧ Equal_d D x f g := by
  obtain ⟨m,c,w,v,all⟩ := j.2
  have e := row.map cell w
  have first := row.map cell p
  have last := row.map cell q
  by_cases low : M.mem z a
  · have small {f x} (h : Leg_d U i k f) (hx : M.mem x a) (u : Level_d f x z) :
        ∃ d, M.IsOrdinal d ∧ M.mem x d ∧ FixedBelow_d D d f := by
      rcases all f h with eq|⟨_,left⟩
      · have cv := v.1
        have a' := eq.1 _ _ (.inr hx) u
        have cc := v.2.2.1.1
        have xc : M.mem x c := by
          rcases o.compare_eq_l Z.1 hx cv with rfl|xc|cx
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a
              (e.level_eq (.inr cv) a' cc ▸ low)).elim
          · exact xc
          have az := e.2.1.2.1 _ _ _ _ cx (.inr hx) cc a'
          exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (o.transitive _ low _ az)).elim
        exact ⟨c,o.mem cv,xc,(eq.symm (row.map cell h) e o).fixed o cv v.2.1⟩
      exact ⟨a,o,hx,left.2.1⟩
    obtain ⟨d,od,xd,fixed⟩ := small p l s
    obtain ⟨d',od',yd,fixed'⟩ := small q r t
    have eq := (first.level_eq (.inr l) (fixed.1 _ xd) s).trans
      (last.level_eq (.inr r) t (fixed'.1 _ yd))
    subst y
    exact ⟨rfl,fixed.compare fixed' first od od' o l xd yd⟩
  have high {f x} (h : Leg_d U i k f) (hx : M.mem x a) (u : Level_d f x z) :
      Equal_d D a f m := by
    rcases all f h with eq|⟨_,left⟩
    · exact eq
    exact (low ((row.map cell h).level_eq (.inr hx) (left.2.1.1 _ hx) u ▸ hx)).elim
  have a' := high p l s
  have b' := high q r t
  exact ⟨e.injective Z o l r (a'.1 _ _ (.inr l) s) (b'.1 _ _ (.inr r) t),
    (a'.trans (b'.symm last e o)).restrict o (.inr l)⟩

theoremₛ Vertical_d.agree (v : Vertical_d D a f p s) (w : Vertical_d D a g q t)
    (first : Embedding_d D a b f) (last : Embedding_d D b c p)
    (full : Embedding_d D a c s) (oa : M.IsOrdinal a) (xa : M.mem x a)
    (xy : Level_d f x y) (u : Equal_d D x f g) (m : Equal_d D y p q) :
    Equal_d D x s t := by
  have e := first.cut oa (.inr xa) xy
  have ox := oa.mem xa
  have bound {j} (h : Le_d j x) : Le_d j a := h.trans (.inr xa) oa
  refine ⟨?_,?_,?_⟩
  · intro i j l r
    obtain ⟨_,_,h,g'⟩ := v.level first last full (bound l) r
    exact w.1 _ _ _ (bound l) (u.1 _ _ l h) (m.1 _ _ (e.le l h) g')
  · intro i x' y' l lab r
    obtain ⟨_,_,h,_⟩ := first.fn.level (bound l)
    obtain ⟨_,z,fx,pz⟩ := v.point first last full (bound l) (first.le (bound l) h) h lab r
    exact w.2.1 _ _ _ _ _ (bound l) lab (u.1 _ _ l h) (u.2.1 _ _ _ l lab fx)
      (m.2.1 _ _ _ (e.le l h) z pz)
  intro i j a' b' l leg r
  have low : Le_d i x := .inr (l.below ox leg.1)
  obtain ⟨_,u',h,_⟩ := first.fn.level (bound low)
  obtain ⟨_,v',k,_⟩ := first.fn.level (bound l)
  obtain ⟨_,z,fx,pz⟩ := v.image first last full (bound l) u' v' h k leg r oa
  exact w.2.2 _ _ _ _ _ _ _ (bound l) leg (u.1 _ _ low h) (u.1 _ _ l k)
    (u.2.2 _ _ _ _ l leg fx) (m.2.2 _ _ _ _ (e.le l k) z pz)

set_predicate AgreementAt_d / morassTwoAgreementAt_m (D U k) in M :=
  ⟪∀ i ∈ k, ∀ a A f g x y z, Cell_d(U,i,a,A) → Leg_d(U,i,k,f) → Leg_d(U,i,k,g) →
    x ∈ a → y ∈ a → Level_d(f,x,z) → Level_d(g,y,z) →
    Same_d(x,y) ∧ Equal_d(D,x,f,g)⟫

theoremₛ Stages_d.progress (s : Stages_d D U H) (Z : M.Models ZF)
    (o : M.IsOrdinal H) (kh : M.mem k H)
    (ih : ∀ j, M.mem j k → AgreementAt_d D U j) : AgreementAt_d D U k := by
  intro i ik a A f g x y z ci fi gi xa ya fx gy
  obtain ⟨c,C,ck⟩ := s.1.cell kh
  have oa := s.ord (o.transitive _ kh _ ik) ci
  have row := s.row kh ck
  have first := row.map ci fi
  have last := row.map ci gi
  have combine (j p q u v : M.Domain) (jk : M.mem j k)
      (ip : Leg_d U i j p) (iq : Leg_d U i j q) (ju : Leg_d U j k u) (jv : Leg_d U j k v)
      (ef : Vertical_d D a p u f) (eg : Vertical_d D a q v g)
      (why : u = v ∨ M.SuccessorOf k j) : x = y ∧ Equal_d D x f g := by
    have jh := o.transitive _ kh _ jk
    obtain ⟨b,B,cj⟩ := s.1.cell jh
    have op := (s.row jh cj).map ci ip
    have oq := (s.row jh cj).map ci iq
    have ou := row.map cj ju
    have ov := row.map cj jv
    obtain ⟨m,_,pm,mz⟩ := ef.level op ou first (.inr xa) fx
    obtain ⟨n,_,qn,nz⟩ := eg.level oq ov last (.inr ya) gy
    have mb := op.lt xa pm
    have nb := oq.lt ya qn
    have same : m = n ∧ Equal_d D m u v := by
      rcases why with rfl|step
      · exact ⟨ou.injective Z (s.ord jh cj) mb nb mz nz,fun _ _ _ h => h,
          fun _ _ _ _ _ h => h,fun _ _ _ _ _ _ h => h⟩
      exact (row.step step cj).agree Z row cj (s.ord jh cj) ju jv mb nb mz nz
    obtain ⟨rfl,uv⟩ := same
    obtain ⟨eq,pq⟩ := ih j jk i ip.1 _ _ _ _ _ _ _ ci ip iq xa ya pm qn
    exact ⟨eq,ef.agree eg op ou first oa xa pm pq uv⟩
  rcases limit_or_next Z (o.mem kh) ik with lim|⟨j,step⟩
  · obtain ⟨j,jk,_,t,p,q,jt,ip,iq,ef,eg⟩ := (row.limit lim).1 _ ik _ _ _ _ ci fi gi
    exact combine j p q t t jk ip iq jt jt ef eg (.inl rfl)
  rcases pred_cases Z step ik with rfl|ij
  · exact (row.step step ci).agree Z row ci oa fi gi xa ya fx gy
  have split := (row.triple ij step.predecessor_mem ci).2
  obtain ⟨p,u,ip,ju,ef⟩ := split _ fi
  obtain ⟨q,v,iq,jv,eg⟩ := split _ gi
  exact combine j p q u v step.predecessor_mem ip iq ju jv ef eg (.inr step)

/-- The model need not be well founded in the metatheory. -/
theoremₛ Stages_d.agreement (s : Stages_d D U H) (Z : M.Models ZF)
    (o : M.IsOrdinal H) (kh : M.mem k H) : AgreementAt_d D U k := by
  obtainₛ F, read := ⟪i ∈ H | ¬ AgreementAt_d(D,U,i)⟫
  apply Classical.byContradiction
  intro n
  obtain ⟨i,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨k,(read k).mpr ⟨kh,n⟩⟩
  obtain ⟨h,bad⟩ := (read i).mp m
  exact bad (s.progress Z o h fun j ji => Classical.byContradiction fun l =>
    min _ ((read j).mpr ⟨o.transitive _ h _ ji,l⟩) ji)

set_predicate AgreementLaw_d / morassTwoAgreementLaw_m () in M :=
  ⟪∀ D U H, Formula.satisfies_isOrdinal_iff(H) → Stages_d(D,U,H) →
    ∀ k ∈ H, AgreementAt_d(D,U,k)⟫

def agreement : Sentence := ⟨morassTwoAgreementLaw_m,morassTwoAgreementLaw_m_freeClosed⟩

theoremₛ agreement_models (Z : M.Models ZF) : M.SatisfiesSentence agreement := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoAgreementLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  exact fun _ _ _ o s _ m => s.agreement Z o m

theoremₛ agreement_derives : Derives ZF agreement :=
  of_models .extensionality fun _ => agreement_models

theoremₛ agreement_in_L_derives : Derives ZF (inL agreement) :=
  in_L _ fun _ h => agreement_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
