import Formalizations.UniversalNull.Fixed

/-! Preservation of simultaneous compression through an invariant factor.
Each element R of I is a tail test. An entry (g,y) means that y is the
input event for the move g at an eligible level. Multiple entries for
the same move are allowed. All joins are taken in the model.

For a variable number of target inputs first normalize the rectangle,
then choose the source family, then use extension_in_model on the
algebras with just those inputs. The global preservation statement
applies when a common ambient algebra and admissible tests are given. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M

section
variable (M : Structure.{u})
/-- r lies below the join of all eligible intersections for every tail.
The upper-bound formulation works without enumerating the tails. -/
set_predicate Runs_d / runs_m (B S G I q r) in M :=
  ⟪∀ R ∈ I, ∀ b ∈ B,
    (∀ g ∈ G, ∀ x ∈ B, ∀ y ∈ B, entry_sat_l(q,x,g) → entry_sat_l(g,y,R) →
      ∀ d ∈ B, entry_sat_l(d,x,S) → entry_sat_l(d,y,S) → entry_sat_l(d,b,S)) →
    entry_sat_l(r,b,S)⟫
end

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Old_d / old_m (A S z B) in M using J :=
  ⟪B ⊆ A ∧ (∀ D, D ⊆ B → ∀ s, BooleanZF.bsup_sat_l(A,S,D,s) → s ∈ B) ∧
    (∀ x ∈ B, ∀ y ∈ B, ∀ d, BooleanZF.meet_sat_d(A,S,x,y,d) → d ∈ B) ∧
    ∀ x ∈ B, ∀ n, BooleanZF.imp_sat_l(A,S,x,z,n) → n ∈ B⟫

set_predicate Extension_d / extension_m () bound in M using J :=
  ⟪∀ A S z B G U I q r v u p, BooleanZF.cba_sat_l(A,S,z) →
    action_sat_l(A,S,G,U) → Old_d(A,S,z,B) → (∃ R, R ∈ I) →
    q ∈ B → r ∈ B → ¬ Formula.satisfies_extensionalEq_iff_eq(r,z) →
    runs_sat_l(B,S,G,I,q,r) → v ∈ U → ceiling_sat_l(S,B,v,u) → u ∈ U →
    entry_sat_l(q,u,S) → p ∈ A →
    (∀ d ∈ A, entry_sat_l(d,q,S) → entry_sat_l(d,v,S) → entry_sat_l(d,p,S)) →
    ∃ t, BooleanZF.meet_sat_d(A,S,r,v,t) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(t,z) ∧
      runs_sat_l(A,S,G,I,p,t)⟫
end

variable {A S z B G U I q r v u p t : M.Domain}

/-- The largest old element below a possibly new upper bound. -/
theoremₛ floor_exists (alg : BooleanZF.Cba_d pairs A S z)
    (old : Old_d pairs A S z B) {c : M.Domain} (hc : M.mem c A) :
    ∃ b, M.mem b B ∧ ent b c S ∧ ∀ d, M.mem d B → ent d c S → ent d b S := by
  obtainₛ D,read := ⟪d ∈ B | entry_sat_l(d,c,S)⟫
  have sub : M.MemberSubset D B := fun d hd => ((read d).mp hd).1
  obtain_dep ⟨b,join⟩ := alg.sup D (fun d hd => old.1 d (sub d hd))
  exact ⟨b,old.2.1 D sub b join,join.2.2 c hc (fun d hd => ((read d).mp hd).2),
    fun d hd dc => join.2.1 d ((read d).mpr ⟨hd,dc⟩)⟩

/-- Only one tail is needed to locate the old event below the projection.
The complement of r is old, so the defining ceiling law gives positivity. -/
theoremₛ intersection_positive (alg : BooleanZF.Cba_d pairs A S z)
    (act : Action_d pairs A S G U) (old : Old_d pairs A S z B)
    (has : ∃ R, M.mem R I) (hr : M.mem r B) (nz : r ≠ z)
    (runs : Runs_d M B S G I q r) (hv : M.mem v U)
    (proj : Ceiling_d M S B v u) (hu : M.mem u U) (qu : ent q u S)
    (cut : BooleanZF.Meet_d pairs A S r v t) : t ≠ z := by
  obtain_dep ⟨R,hR⟩ := has
  obtain ⟨ua,fix⟩ := (act.2.2.2.2 u).mp hu
  have ru : ent r u S := by
    apply runs R hR u proj.1
    intro g hg x hx y _ qx _ d hd dx _
    have xu := ((act.1 g hg).2 q u x u qx (fix g hg)).mp qu
    exact alg.order.trans d x u (old.1 d hd) (old.1 x hx) ua dx xu
  intro eq
  have ra := old.1 r hr
  have va := ((act.2.2.2.2 v).mp hv).1
  obtain_dep ⟨n,neg⟩ := alg.imp r z ra alg.bot_mem
  have vn : ent v n S := (neg.adjoint_l pairs alg.order va
    (BooleanZF.meet_comm_d pairs cut)).mpr (eq ▸ alg.order.refl z alg.bot_mem)
  have un := (proj.2 n (old.2.2.2 r hr n neg)).mpr vn
  exact nz (alg.toBoolean_d.disjoint_l pairs ra ra neg (alg.order.refl r ra)
    (alg.order.trans r u n ra ua neg.1 ru un))

/-- Lift a tail bound through a fixed factor. Even when the test family is
not externally standard, the same intersection works for all its members. -/
theoremₛ extension_in_model : Extension_d pairs := by
  intro A S z B G U I q r v u p alg act old has hq hr nz runs hv proj hu qu hp rect
  obtain ⟨va,fix⟩ := (act.2.2.2.2 v).mp hv
  have ra := old.1 r hr
  obtain_dep ⟨t,cut⟩ := alg.meet r v ra va
  refine ⟨t,cut,intersection_positive Z alg act old has hr nz runs hv proj hu qu cut,?_⟩
  intro R hR b hb upper
  obtain_dep ⟨c,imp⟩ := alg.imp v b va hb
  obtain_dep ⟨s,hs,sc,floorLe⟩ := floor_exists Z alg old imp.1
  apply (imp.adjoint_l pairs alg.order ra cut).mp
  apply alg.order.trans r s c ra (old.1 s hs) imp.1 _ sc
  apply runs R hR s hs
  intro g hg x hx y hy qx gy d hd dx dy
  have da := old.1 d hd
  apply floorLe d hd
  apply (imp.2 d da).mpr
  intro m meet
  obtain ⟨md,mv⟩ := BooleanZF.meet_bounds_d pairs alg.order meet
  obtain ⟨bij,move⟩ := act.1 g hg
  obtain_dep ⟨j,hj,pj⟩ := bij.1.1.2.2 p hp
  obtain_dep ⟨k,hk,km⟩ := bij.2 m meet.1
  have kq := (move k q m x km qx).mpr
    (alg.order.trans m d x meet.1 da (old.1 x hx) md dx)
  have kv := (move k v m v km (fix g hg)).mpr mv
  exact upper g hg j hj y (old.1 y hy) pj gy m meet.1
    ((move k p m j km pj).mp (rect k hk kq kv))
    (alg.order.trans m d y meet.1 da (old.1 y hy) md dy)

def extension : Sentence := ⟨extension_m,extension_m_freeClosed⟩

theoremₛ derives_extension : Derives ZFC extension := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (extension_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (extension_in_model z)

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Works_d / works_m (B S z G T q) in M using J :=
  ⟪∃ I ∈ T, (∃ R, R ∈ I) ∧ ∃ r ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(r,z) ∧
    runs_sat_l(B,S,G,I,q,r)⟫

set_predicate Preservation_d / preservation_m () bound in M using J :=
  ⟪∀ A S z B Q G U T, BooleanZF.cba_sat_l(A,S,z) → action_sat_l(A,S,G,U) →
    Old_d(A,S,z,B) → (∀ x ∈ B, ∀ y, moves_sat_l(G,x,y) → y ∈ B) →
    Q ⊆ B → (∀ x ∈ Q, ∀ y ∈ Q, ∀ m, BooleanZF.meet_sat_d(A,S,x,y,m) → m ∈ Q) →
    (∀ s ∈ Q, ¬ Formula.satisfies_extensionalEq_iff_eq(s,z) → Works_d(B,S,z,G,T,s)) →
    ∀ p ∈ A, ∀ q ∈ Q, ∀ v ∈ U,
    (∀ b ∈ B, entry_sat_l(v,b,S) → ∃ e ∈ Q, entry_sat_l(v,e,S) ∧ entry_sat_l(e,b,S)) →
    ∀ d, BooleanZF.meet_sat_d(A,S,q,v,d) →
    ¬ Formula.satisfies_extensionalEq_iff_eq(d,z) → entry_sat_l(d,p,S) →
    Works_d(A,S,z,G,T,p)⟫
end

theoremₛ reverse_neg (alg : BooleanZF.Cba_d pairs A S z)
    {x y n l : M.Domain} (hx : M.mem x A) (hy : M.mem y A)
    (xn : BooleanZF.Imp_d pairs A S x z n) (yl : BooleanZF.Imp_d pairs A S y z l)
    (xy : ent x y S) : ent l n S := by
  apply (xn.2 l yl.1).mpr
  intro d meet
  obtain ⟨dl,dx⟩ := BooleanZF.meet_bounds_d pairs alg.order meet
  have dz := alg.toBoolean_d.disjoint_l pairs hy meet.1 yl
    (alg.order.trans d x y meet.1 hx hy dx xy) dl
  exact dz ▸ alg.order.refl z alg.bot_mem

/-- The projection of a fixed factor to an invariant complete subalgebra
is fixed. No common-base projection is required as additional data. -/
theoremₛ fixed_ceiling (alg : BooleanZF.Cba_d pairs A S z)
    (act : Action_d pairs A S G U) (old : Old_d pairs A S z B)
    (stable : ∀ x, M.mem x B → ∀ y, Moves_d pairs G x y → M.mem y B) (hv : M.mem v U) :
    ∃ u, Ceiling_d M S B v u ∧ M.mem u U ∧ ent v u S := by
  obtain ⟨va,fix⟩ := (act.2.2.2.2 v).mp hv
  obtain_dep ⟨n,vn⟩ := alg.imp v z va alg.bot_mem
  obtain_dep ⟨b,hb,bn,below⟩ := floor_exists Z alg old vn.1
  have ba := old.1 b hb
  obtain_dep ⟨u,bu⟩ := alg.imp b z ba alg.bot_mem
  have ub := old.2.2.2 b hb u bu
  have double x (hx : M.mem x A) a (neg : BooleanZF.Imp_d pairs A S x z a) :
      BooleanZF.Imp_d pairs A S a z x := by
    obtain_dep ⟨y,yn⟩ := alg.imp a z neg.1 alg.bot_mem
    exact (alg.double_neg x a y hx neg yn) ▸ yn
  have vu := reverse_neg Z alg ba vn.1 bu (double v va n vn) bn
  have least x (hx : M.mem x B) (vx : ent v x S) : ent u x S := by
    have xa := old.1 x hx
    obtain_dep ⟨l,xl⟩ := alg.imp x z xa alg.bot_mem
    have lb := below l (old.2.2.2 x hx l xl) (reverse_neg Z alg va xa vn xl vx)
    exact reverse_neg Z alg xl.1 ba (double x xa l xl) bu lb
  refine ⟨u,⟨ub,fun x hx => ⟨fun ux => alg.order.trans v u x va bu.1 (old.1 x hx) vu ux,
    least x hx⟩⟩,(act.2.2.2.2 u).mpr ⟨bu.1,?_⟩,vu⟩
  intro g hg
  obtain ⟨bij,move⟩ := act.1 g hg
  obtain_dep ⟨s,hs,us⟩ := bij.1.1.2.2 u bu.1
  obtain_dep ⟨t,_,tu⟩ := bij.2 u bu.1
  have le := least s (stable u ub s ⟨g,hg,us⟩) ((move v u v s (fix g hg) us).mp vu)
  have ut := least t (stable u ub t (act.2.2.1 t u ⟨g,hg,tu⟩))
    ((move v t v u (fix g hg) tu).mpr vu)
  have eq := alg.order.antisymm s u hs bu.1 ((move u t s u us tu).mp ut) le
  exact eq ▸ us

/-- Normalize any positive rectangle before invoking old compression.
The admissible families T stay unchanged, including all source constraints. -/
theoremₛ preservation_in_model : Preservation_d pairs := by
  intro A S z B Q G U T alg act old stable sub closed works p hp q hq v hv base d meet nz dp
  obtain_dep ⟨u,proj,hu,vu⟩ := fixed_ceiling Z alg act old stable hv
  obtain_dep ⟨e,he,ve,eu⟩ := base u proj.1 vu
  have ue := (proj.2 e (sub e he)).mpr ve
  have eq := alg.order.antisymm e u (old.1 e (sub e he)) (old.1 u proj.1) eu ue
  have uq : M.mem u Q := eq ▸ he
  have qa := old.1 q (sub q hq)
  have va := ((act.2.2.2.2 v).mp hv).1
  have ua := old.1 u proj.1
  obtain_dep ⟨s,cut⟩ := alg.meet q u qa ua
  have sq' := closed q hq u uq s cut
  have hs := sub s sq'
  obtain ⟨sq,su⟩ := BooleanZF.meet_bounds_d pairs alg.order cut
  obtain ⟨dq,dv⟩ := BooleanZF.meet_bounds_d pairs alg.order meet
  have ds := (cut.2 d meet.1).mpr ⟨dq,alg.order.trans d v u meet.1 va ua dv vu⟩
  have sn : s ≠ z := fun eq => nz (alg.order.antisymm d z meet.1 alg.bot_mem (eq ▸ ds)
    (alg.bot_le d meet.1))
  obtain_dep ⟨I,hI,has,r,hr,rn,runs⟩ := works s sq' sn
  have rect x (hx : M.mem x A) (xs : ent x s S) (xv : ent x v S) : ent x p S := alg.order.trans x d p hx meet.1 hp
    ((meet.2 x hx).mpr ⟨alg.order.trans x s q hx cut.1 qa xs sq,xv⟩) dp
  obtain_dep ⟨t,mt,tn,lifted⟩ := extension_in_model Z A S z B G U I s r v u p
    alg act old has hs hr rn runs hv proj hu su hp rect
  exact ⟨I,hI,has,t,mt.1,tn,lifted⟩

def preservation : Sentence := ⟨preservation_m,preservation_m_freeClosed⟩

theoremₛ derives_preservation : Derives ZFC preservation := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (preservation_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (preservation_in_model z)

/- At a limit only the original upper conditions need be dense.
The algebra after adjoining the random inputs can depend on the selected
stage. Its copies are regarded as subalgebras via their complete embeddings. -/
variable (J : kpair_convention_l.Interpretation M) in
set_predicate Limit_d / limit_m () bound in M using J :=
  ⟪∀ A S z G U T P, BooleanZF.cba_sat_l(A,S,z) → action_sat_l(A,S,G,U) →
    P ⊆ A → (∀ p ∈ P, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) →
      ∃ B q, Old_d(A,S,z,B) ∧ q ∈ B ∧ entry_sat_l(q,p,S) ∧ Works_d(B,S,z,G,T,q)) →
    ∀ p ∈ P, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) → Works_d(A,S,z,G,T,p)⟫

theoremₛ limit_in_model : Limit_d pairs := by
  intro A S z G U T P alg act sub dense p hp nz
  obtain_dep ⟨B,q,old,hq,qp,I,hI,has,r,hr,rn,runs⟩ := dense p hp nz
  obtain_dep ⟨v,top⟩ := alg.sup A (fun _ h => h)
  have vt := top.2.1
  have vb := old.2.2.2 z (by
    obtainₛ D,empty := ⟪x ∈ B | ¬ x = x⟫
    exact old.2.1 D (fun x hx => ((empty x).mp hx).1) z
      ⟨alg.bot_mem,fun x hx => False.elim (((empty x).mp hx).2 rfl),fun b hb _ => alg.bot_le b hb⟩)
    v ⟨top.1,fun d hd => ⟨fun _ m meet => (BooleanZF.meet_bounds_d pairs alg.order meet).2,
      fun _ => vt d hd⟩⟩
  have fixed : M.mem v U := by
    apply (act.2.2.2.2 v).mpr
    refine ⟨top.1,?_⟩
    intro g hg
    obtain ⟨bij,move⟩ := act.1 g hg
    obtain_dep ⟨x,hx,vx⟩ := bij.1.1.2.2 v top.1
    obtain_dep ⟨y,hy,yv⟩ := bij.2 v top.1
    have eq := alg.order.antisymm x v hx top.1 (vt x hx)
      ((move y v v x yv vx).mp (vt y hy))
    exact eq ▸ vx
  obtain_dep ⟨t,meet,tn,lifted⟩ := extension_in_model Z A S z B G U I q r v v p
    alg act old has hq hr rn runs fixed ⟨vb,fun _ _ => Iff.rfl⟩ fixed
    (vt q (old.1 q hq)) (sub p hp)
    (fun d hd dq _ => alg.order.trans d q p hd (old.1 q hq) (sub p hp) dq qp)
  exact ⟨I,hI,has,t,meet.1,tn,lifted⟩

def limit : Sentence := ⟨limit_m,limit_m_freeClosed⟩

theoremₛ derives_limit : Derives ZFC limit := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (limit_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (limit_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
