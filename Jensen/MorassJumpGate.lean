import MorassStraightGate

/-! # Straight gates below the next mark

Take the first marked path strictly above the chosen path. Gaps hidden
by lower marks cannot meet that open interval. At a stable jump the
identity from the preceding row also keeps the old arrow strictly below
the next mark.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate StableJumps_d / stableJumps_m (D h Q) in M :=
  ⟪∀ q ∈ Q, ∀ i ∈ h, ∃ j ∈ h, i ∈ j ∧ ∃ k u B,
    Formula.satisfies_isSuccessor_iff(j,k) ∧ Cell_d(D,k,u,B) ∧ Stable_d(D,Q,q,j,u)⟫

theoremₛ StableJumps_d.stable (jump : StableJumps_d D h Q) :
    StableMarks_d D h Q := by
  intro q mq i ih
  obtain ⟨j,jh,ij,_,u,_,_,_,a⟩ := jump _ mq i ih
  exact ⟨j,jh,ij,u,a⟩

theoremₛ StableJumps_d.jumps (jump : StableJumps_d D h Q) (mq : M.mem q Q) :
    Jumps_d D h q := by
  intro i ih
  obtain ⟨j,jh,ij,k,u,B,s,c,a⟩ := jump _ mq i ih
  exact ⟨j,jh,ij,k,u,B,s,c,a.1⟩

set_predicate RecurrentJumps_d / recurrentJumps_m (D h Q) in M :=
  ⟪∀ q ∈ Q, ∀ i ∈ h, ∃ j ∈ h, i ∈ j ∧ ∃ k u B,
    Formula.satisfies_isSuccessor_iff(j,k) ∧ Cell_d(D,k,u,B) ∧ Recurrent_d(D,h,Q,q,j,u)⟫

theoremₛ StableJumps_d.recurrent (jump : StableJumps_d D h Q) (ctx : Limit Z D h)
    (chain : Chain_d D h Q) : RecurrentJumps_d D h Q := by
  intro q mq i ih
  obtain ⟨j,jh,ij,k,u,B,s,c,d⟩ := jump _ mq i ih
  exact ⟨j,jh,ij,k,u,B,s,c,d.recurrent ctx (chain.2.1 _ mq)⟩

theoremₛ RecurrentJumps_d.marks (jump : RecurrentJumps_d D h Q) :
    RecurrentMarks_d D h Q := by
  intro q mq i ih
  obtain ⟨j,jh,ij,_,u,_,_,_,a⟩ := jump _ mq i ih
  exact ⟨j,jh,ij,u,a⟩

theoremₛ RecurrentJumps_d.jumps (jump : RecurrentJumps_d D h Q) (mq : M.mem q Q) :
    Jumps_d D h q := by
  intro i ih
  obtain ⟨j,jh,ij,k,u,B,s,c,a⟩ := jump _ mq i ih
  exact ⟨j,jh,ij,k,u,B,s,c,a.1⟩

theoremₛ Recurrent_d.clear (s : Recurrent_d D h Q q j a)
    (ctx : Limit Z D h) (chain : Chain_d D h Q) (hp : Path_d D h p) (mq : M.mem q Q)
    (min : ∀ t, M.mem t Q → Below_d D p t → UnderPath_d D q t) :
    ClearAbove D h q p j a := by
  have hq := chain.2.1 _ mq
  intro r t y hr ht d pr rt
  have fresh (u) (mu : M.mem u Q) (uq : Below_d D u q) (ru : UnderPath_d D r u) : False := by
    have hu := chain.2.1 _ mu
    have pu : Below_d D p u := by
      rcases ru with eq|l
      · exact eq ▸ pr
      exact ctx.trans hp hr hu pr l
    rcases min u mu pu with eq|l
    · exact hu.ne uq Z eq.symm
    exact ctx.asymm hq hu l uq
  obtain ⟨b,_,v⟩ := s.pull ctx chain hq ht hr d rt fresh
  exact ⟨b,v.shadow⟩

theoremₛ Stable_d.clear (s : Stable_d D Q q j a)
    (ctx : Limit Z D h) (chain : Chain_d D h Q) (hp : Path_d D h p) (mq : M.mem q Q)
    (min : ∀ t, M.mem t Q → Below_d D p t → UnderPath_d D q t) :
    ClearAbove D h q p j a :=
  (s.recurrent ctx (chain.2.1 _ mq)).clear ctx chain hp mq min

theoremₛ Chain_d.recurrent_below (chain : Chain_d D h Q)
    (ctx : Limit Z D h) (ord : OrderedMarks_d D Q) (jump : RecurrentJumps_d D h Q)
    (inc : Inclusions_d D h) (st : Straighten_d D h) (sub : M.MemberSubset Q P)
    (hp : Path_d D h p) (ix : Rd_entry_d i x p)
    (ex : ∃ q, M.mem q Q ∧ Below_d D p q) :
    ∃ j q a z g, M.mem q P ∧ Rd_entry_d j a q ∧ Shadow_d D p q j z ∧
      Map_d D i j g ∧ Rd_entry_d x z g ∧ (∀ u v, Rd_entry_d u v g → M.mem v a) ∧
      Straight_d g z ∧ ClearAbove D h q p j a := by
  obtainₛ A,read := ⟪q ∈ Q | Below_d(D,p,q)⟫
  obtain ⟨t,mt,l⟩ := ex
  obtain ⟨q,qa,m⟩ := ord A (fun _ e => ((read _).mp e).1) ⟨t,(read t).mpr ⟨mt,l⟩⟩
  obtain ⟨mq,r,_,_,d⟩ := (read _).mp qa
  have hq := chain.2.1 _ mq
  obtain ⟨n,nh,in',rn⟩ := ctx.above (hp.idx ix) (hp.idx d.1)
  obtain ⟨j,jh,nj,k,u,B,s,c,a⟩ := jump _ mq n nh
  have kj := s.predecessor_mem
  have kh := ctx.down jh kj
  have ik : M.mem i k := by
    rcases pred_cases Z s nj with rfl|nk
    · exact in'
    exact ctx.earlier kh nk in'
  obtain ⟨z,jz⟩ := hp.get jh
  have b := d.later ctx.toStage hp hq (ctx.earlier jh nj rn) jz a.1
  obtain ⟨v,kv⟩ := hp.get kh
  obtain ⟨f,mf,fix⟩ := ctx.fixed_map inc jh kj c
  obtain rfl := ctx.uniq jh (hp.edge kj kv jz) ⟨f,mf,fix _ b.lt⟩
  obtain ⟨g,mg,xz,sg⟩ := st k kh _ _ _ (hp.edge ik ix kv)
  exact ⟨j,q,u,_,g,sub q mq,a.1,b.shadow,ctx.raise_map inc jh kj mg,xz,
    fun _ _ e => ctx.point kh c (ctx.bounds kh mg e).2,sg,
    a.clear ctx chain hp mq fun _ e l => m _ ((read _).mpr ⟨e,l⟩)⟩

theoremₛ Chain_d.straight_below (chain : Chain_d D h Q)
    (ctx : Limit Z D h) (ord : OrderedMarks_d D Q) (jump : StableJumps_d D h Q)
    (inc : Inclusions_d D h) (st : Straighten_d D h) (sub : M.MemberSubset Q P)
    (hp : Path_d D h p) (ix : Rd_entry_d i x p)
    (ex : ∃ q, M.mem q Q ∧ Below_d D p q) :
    ∃ j q a z g, M.mem q P ∧ Rd_entry_d j a q ∧ Shadow_d D p q j z ∧
      Map_d D i j g ∧ Rd_entry_d x z g ∧ (∀ u v, Rd_entry_d u v g → M.mem v a) ∧
      Straight_d g z ∧ ClearAbove D h q p j a :=
  chain.recurrent_below ctx ord (jump.recurrent ctx chain) inc st sub hp ix ex

theoremₛ Closure_d.recurrent_room (c : Closure_d D h Q P)
    (ctx : Limit Z D h) (chain : Chain_d D h Q) (ord : OrderedMarks_d D Q)
    (jump : RecurrentJumps_d D h Q) (inc : Inclusions_d D h) (st : Straighten_d D h)
    (more : ∀ p, M.mem p Q → ∃ q, M.mem q Q ∧ Below_d D p q) :
    StraightRoom D h P := by
  intro p i x mp ix
  obtain ⟨hp,t,mt,b⟩ := (c _).mp mp
  apply chain.recurrent_below ctx ord jump inc st (c.sub chain) hp ix
  rcases b with rfl|l
  · exact more _ mt
  exact ⟨_,mt,l⟩

theoremₛ Closure_d.straight_room (c : Closure_d D h Q P)
    (ctx : Limit Z D h) (chain : Chain_d D h Q) (ord : OrderedMarks_d D Q)
    (jump : StableJumps_d D h Q) (inc : Inclusions_d D h) (st : Straighten_d D h)
    (more : ∀ p, M.mem p Q → ∃ q, M.mem q Q ∧ Below_d D p q) :
    StraightRoom D h P :=
  c.recurrent_room ctx chain ord (jump.recurrent ctx chain) inc st more

end InfinitaryCombinatorics.Jensen.Morass
