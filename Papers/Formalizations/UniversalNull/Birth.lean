import Formalizations.UniversalNull.Support
import YesMetaZFC.Model.SetTheory.TransfiniteChoice
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! The two-valued state at birth. A ground Boolean algebra in a larger
universe may no longer be complete. The construction uses only binary
meets, bottom and the existence of complements. The chain construction
follows the recursion pattern of YesMetaZFC's FilterZF.uf_extend_l. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.InnerModel
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M

section
variable (M : Structure.{u})
set_predicate Base_d / base_m (B S z F) in M :=
  ⟪F ⊆ B ∧ z ∉ F ∧ (∃ x, x ∈ F) ∧ ∀ x ∈ F, ∀ y ∈ F,
    ∃ d ∈ F, entry_sat_l(d,x,S) ∧ entry_sat_l(d,y,S)⟫
set_predicate Upper_d / upper_m (B S z F s G) in M :=
  ⟪Base_d(B,S,z,G) ∧ F ⊆ G ∧ ∀ i H, entry_sat_l(i,H,s) → H ⊆ G⟫
end

section
variable (J : kpair_convention_l.Interpretation M) (E : Extensional M)
set_predicate Step_d / step_m (B S z F e s G) in M using J,E :=
  ⟪upper_sat_l(B,S,z,F,s,G) ∧ ∀ i x, Formula.satisfies_isSequenceOfLength_iff(s,i) →
    entry_sat_l(i,x,e) → (∃ H, upper_sat_l(B,S,z,F,s,H) ∧ x ∈ H) → x ∈ G⟫
end

variable {B S z F w G : M.Domain}

include Z in
/-- Maximal directed positive extension. The recursion is indexed by an
ordinal of the model enumerating B, including nonstandard stages. -/
theoremₛ maximal (hw : M.IsOmega w) (hf : Base_d M B S z F) :
    ∃ U, Base_d M B S z U ∧ M.MemberSubset F U ∧
      ∀ H, Base_d M B S z H → M.MemberSubset U H → M.MemberSubset H U := by
  classical
  let I := kp_pair_l (ZF.modelsKP zf)
  obtain_dep ⟨α,e,ord,fn,onto⟩ := ZFC.ordinal_enum_l Z I B
  let ρ : Env M 5 := ⟨fun i => [B,S,z,F,e].get i,fun _ => B⟩
  let ψ : BinarySchema 5 := {
    code := closedₛ step_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
  have read s G : ψ.denote ρ s G ↔ Step_d I B S z F e s G := readₛ step_sat_l I Z.1 ..
  have union {γ s : M.Domain} (hs : M.IsRecursiveSequence I (ψ.denote ρ) s γ) :
      ∃ U, Upper_d M B S z F s U := by
    obtainₛ R,ran := ⟪ranₛ(s)⟫ via hs.1.2
    obtainₛ L,un := ⟪⋃R⟫
    obtainₛ U,join := ⟪F ∪ L⟫
    have uf : M.MemberSubset F U := fun x hx => (join x).mpr (.inl hx)
    have us i A (ia : ent i A s) : M.MemberSubset A U := fun x hx =>
      (join x).mpr (.inr ((un x).mpr ⟨A,(ran A).mpr ⟨i,ia⟩,hx⟩))
    have stage i A (ia : ent i A s) : ∃ t, M.IsRestrictionOf I t s i ∧
        Upper_d M B S z F t A := by
      obtain_dep ⟨t,res,h⟩ := hs.2 i ((hs.1.2.2 i).mpr ⟨A,ia⟩) A ia
      exact ⟨t,res,((read t A).mp h).1⟩
    have part i A (ia : ent i A s) : Base_d M B S z A ∧ M.MemberSubset F A := by
      obtain_dep ⟨_,_,h⟩ := stage i A ia
      exact ⟨h.1,h.2.1⟩
    have locate x (h : M.mem x U) : M.mem x F ∨ ∃ i A, ent i A s ∧ M.mem x A := by
      rcases (join x).mp h with f | l
      · exact .inl f
      obtain_dep ⟨A,ar,xa⟩ := (un x).mp l
      obtain_dep ⟨i,ia⟩ := (ran A).mp ar
      exact .inr ⟨i,A,ia,xa⟩
    have keep i A j D (ia : ent i A s) (jd : ent j D s) (ji : M.mem j i) : M.MemberSubset D A := by
      obtain_dep ⟨t,res,h⟩ := stage i A ia
      exact h.2.2 j D ((res.2 j D).mpr ⟨ji,jd⟩)
    obtain_dep ⟨a,ha⟩ := hf.2.2.1
    refine ⟨U,⟨?_,?_,⟨a,uf a ha⟩,?_⟩,uf,us⟩
    · intro x hx
      rcases locate x hx with f | ⟨i,A,ia,xa⟩
      · exact hf.1 x f
      exact (part i A ia).1.1 x xa
    · intro hz
      rcases locate z hz with f | ⟨i,A,ia,za⟩
      · exact hf.2.1 f
      exact (part i A ia).1.2.1 za
    intro x hx y hy
    have both A (h : Base_d M B S z A) (sub : M.MemberSubset A U)
        (xa : M.mem x A) (ya : M.mem y A) : ∃ d, M.mem d U ∧ ent d x S ∧ ent d y S := by
      obtain_dep ⟨d,hd,le⟩ := h.2.2.2 x xa y ya
      exact ⟨d,sub d hd,le⟩
    rcases locate x hx with xf | ⟨i,A,ia,xa⟩ <;> rcases locate y hy with yf | ⟨j,D,jd,yd⟩
    · exact both F hf uf xf yf
    · exact both D (part j D jd).1 (us j D jd) ((part j D jd).2 x xf) yd
    · exact both A (part i A ia).1 (us i A ia) xa ((part i A ia).2 y yf)
    rcases hs.1.1.wellOrder.linear.compare i ((hs.1.2.2 i).mpr ⟨A,ia⟩)
        j ((hs.1.2.2 j).mpr ⟨D,jd⟩) with eq | ij | ji
    · have same := Z.1.eq_of_same_members i j eq
      exact both D (part j D jd).1 (us j D jd) (hs.1.2.1.2 j A D (same ▸ ia) jd ▸ xa) yd
    · exact both D (part j D jd).1 (us j D jd) (keep j D i A jd ia ij x xa) yd
    exact both A (part i A ia).1 (us i A ia) xa (keep i A j D ia jd ji y yd)
  have step i s (hi : M.mem i α) (hs : M.IsRecursiveSequence I (ψ.denote ρ) s i) :
      ∃ G, ψ.denote ρ s G := by
    obtain_dep ⟨x,_,ix⟩ := fn.2.2 i hi
    have eq j y (len : M.IsSequenceOfLength I s j) (jy : ent j y e) : y = x := by
      have ji := Z.1.eq_of_same_members j i (fun n => (len.2.2 n).trans (hs.1.2.2 n).symm)
      exact fn.1.2 i y x (ji ▸ jy) ix
    by_cases h : ∃ H, Upper_d M B S z F s H ∧ M.mem x H
    · obtain_dep ⟨H,upper,xh⟩ := h
      exact ⟨H,(read s H).mpr ⟨upper,fun j y len jy _ => (eq j y len jy).symm ▸ xh⟩⟩
    obtain_dep ⟨H,upper⟩ := union hs
    exact ⟨H,(read s H).mpr ⟨upper,fun j y len jy near => (h ((eq j y len jy) ▸ near)).elim⟩⟩
  obtain_dep ⟨s,hs⟩ := ZFC.transfinite_dependent_choice_l I Z hw ord ψ ρ step
  obtain_dep ⟨U,hU⟩ := union hs
  refine ⟨U,hU.1,hU.2.1,?_⟩
  intro H hh sub x hx
  obtain_dep ⟨i,hi,ix⟩ := onto x (hh.1 x hx)
  obtain_dep ⟨G,ig⟩ := (hs.1.2.2 i).mp hi
  obtain_dep ⟨t,res,run⟩ := hs.2 i hi G ig
  have len : M.IsSequenceOfLength I t i := by
    refine ⟨ord.mem hi,⟨res.1,fun j a b ja jb =>
      hs.1.2.1.2 j a b ((res.2 j a).mp ja).2 ((res.2 j b).mp jb).2⟩,?_⟩
    intro j
    exact ⟨fun hj => ((hs.1.2.2 j).mp (ord.transitive i hi j hj)).imp
      fun a ja => (res.2 j a).mpr ⟨hj,ja⟩,fun ⟨a,ja⟩ => ((res.2 j a).mp ja).1⟩
  have upper : Upper_d M B S z F t H := ⟨hh,fun a ha => sub a (hU.2.1 a ha),
    fun j A ja a ha => sub a (hU.2.2 j A ((res.2 j A).mp ja).2 a ha)⟩
  exact hU.2.2 i G ig x (((read t G).mp run).2 i x len ix ⟨H,upper,hx⟩)

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Algebra_d / algebra_m (B S z) in M using J :=
  ⟪(∀ a ∈ B, entry_sat_l(a,a,S)) ∧
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, entry_sat_l(a,b,S) → entry_sat_l(b,c,S) → entry_sat_l(a,c,S)) ∧
    (∀ a ∈ B, ∀ b ∈ B, entry_sat_l(a,b,S) → entry_sat_l(b,a,S) →
      Formula.satisfies_extensionalEq_iff_eq(a,b)) ∧
    z ∈ B ∧ (∀ a ∈ B, entry_sat_l(z,a,S)) ∧
    (∀ a ∈ B, ∀ b ∈ B, ∃ c, BooleanZF.meet_sat_d(B,S,a,b,c)) ∧
    ∀ a ∈ B, ∃ n, BooleanZF.imp_sat_l(B,S,a,z,n)⟫
set_predicate State_d / state_m (B S z U) in M using J :=
  ⟪base_sat_l(B,S,z,U) ∧ (∀ x ∈ U, ∀ y ∈ B, entry_sat_l(x,y,S) → y ∈ U) ∧
    (∀ x ∈ B, ∀ y ∈ B, ∀ m, BooleanZF.meet_sat_d(B,S,x,y,m) → (m ∈ U ↔ x ∈ U ∧ y ∈ U)) ∧
    ∀ x ∈ B, ∀ n, BooleanZF.imp_sat_l(B,S,x,z,n) → (n ∈ U ↔ x ∉ U)⟫
set_predicate Joint_d / joint_m () bound in M using J :=
  ⟪∀ w B S z F G, Formula.satisfies_isOmega_iff(w) → Algebra_d(B,S,z) →
    base_sat_l(B,S,z,F) → base_sat_l(B,S,z,G) →
    (∀ f ∈ F, ∀ g ∈ G, ∀ d, BooleanZF.meet_sat_d(B,S,f,g,d) →
      ¬ Formula.satisfies_extensionalEq_iff_eq(d,z)) →
    ∃ U, State_d(B,S,z,U) ∧ F ⊆ U ∧ G ⊆ U⟫
end

theoremₛ order (alg : Algebra_d pairs B S z) : BooleanZF.Order_d pairs B S :=
  ⟨alg.1,fun a b c ha hb hc => alg.2.1 a ha b hb c hc,
    fun a b ha hb => alg.2.2.1 a ha b hb⟩

/-- Form the directed base of all positive rectangles. Neither family
is required to decide any dense sets of a joint extension. -/
theoremₛ rectangles (alg : Algebra_d pairs B S z)
    (hf : Base_d M B S z F) (hg : Base_d M B S z G)
    (pos : ∀ f, M.mem f F → ∀ g, M.mem g G → ∀ d, BooleanZF.Meet_d pairs B S f g d → d ≠ z) :
    ∃ H, Base_d M B S z H ∧ M.MemberSubset F H ∧ M.MemberSubset G H := by
  have o := order Z alg
  have meet := alg.2.2.2.2.2.1
  obtainₛ H,read := ⟪x ∈ B | ∃ f ∈ F, ∃ g ∈ G, ∀ d, BooleanZF.meet_sat_d(B,S,f,g,d) →
    entry_sat_l(d,x,S)⟫ using pairs
  obtain_dep ⟨f₀,hf₀⟩ := hf.2.2.1
  obtain_dep ⟨g₀,hg₀⟩ := hg.2.2.1
  have fh : M.MemberSubset F H := fun f h => (read f).mpr ⟨hf.1 f h,f,h,g₀,hg₀,
    fun _ m => (BooleanZF.meet_bounds_d pairs o m).1⟩
  have gh : M.MemberSubset G H := fun g h => (read g).mpr ⟨hg.1 g h,f₀,hf₀,g,h,
    fun _ m => (BooleanZF.meet_bounds_d pairs o m).2⟩
  refine ⟨H,⟨fun x hx => ((read x).mp hx).1,?_,⟨f₀,fh f₀ hf₀⟩,?_⟩,fh,gh⟩
  · intro hz
    obtain_dep ⟨zb,f,h,g,k,low⟩ := (read z).mp hz
    obtain_dep ⟨d,m⟩ := meet f (hf.1 f h) g (hg.1 g k)
    exact pos f h g k d m (o.antisymm d z m.1 zb (low d m) (alg.2.2.2.2.1 d m.1))
  intro x hx y hy
  obtain_dep ⟨xb,f,h,g,k,lx⟩ := (read x).mp hx
  obtain_dep ⟨yb,a,ha,b,hb,ly⟩ := (read y).mp hy
  obtain_dep ⟨r,hr,rf,ra⟩ := hf.2.2.2 f h a ha
  obtain_dep ⟨s,hs,sg,sb⟩ := hg.2.2.2 g k b hb
  have rb := hf.1 r hr
  have sb' := hg.1 s hs
  obtain_dep ⟨d,m⟩ := meet r rb s sb'
  obtain_dep ⟨i,mi⟩ := meet f (hf.1 f h) g (hg.1 g k)
  obtain_dep ⟨j,mj⟩ := meet a (hf.1 a ha) b (hg.1 b hb)
  refine ⟨d,(read d).mpr ⟨m.1,r,hr,s,hs,fun u mu => ?_⟩,?_,?_⟩
  · exact (m.2 u mu.1).mpr (BooleanZF.meet_bounds_d pairs o mu)
  · exact o.trans d i x m.1 mi.1 xb
      (m.mono_l pairs o rb sb' (hf.1 f h) (hg.1 g k) mi rf sg) (lx i mi)
  exact o.trans d j y m.1 mj.1 yb
    (m.mono_l pairs o rb sb' (hf.1 a ha) (hg.1 b hb) mj ra sb) (ly j mj)

theoremₛ state_of_maximal (alg : Algebra_d pairs B S z) (hf : Base_d M B S z F)
    (maxi : ∀ H, Base_d M B S z H → M.MemberSubset F H → M.MemberSubset H F) :
    State_d pairs B S z F := by
  have o := order Z alg
  have meet := alg.2.2.2.2.2.1
  have add (x) (hx : M.mem x B)
      (pos : ∀ f, M.mem f F → ∀ d, BooleanZF.Meet_d pairs B S f x d → d ≠ z) : M.mem x F := by
    obtainₛ G,one := ⟪y ∈ B | y = x⟫
    have equal y (hy : M.mem y G) := ((one y).mp hy).2
    have xg := (one x).mpr ⟨hx,rfl⟩
    have hg : Base_d M B S z G := by
      refine ⟨fun y hy => ((one y).mp hy).1,?_,⟨x,xg⟩,?_⟩
      · intro hz
        obtain_dep ⟨f,h⟩ := hf.2.2.1
        obtain_dep ⟨d,m⟩ := meet f (hf.1 f h) x hx
        exact pos f h d m (o.antisymm d z m.1 alg.2.2.2.1
          ((equal z hz).symm ▸ (BooleanZF.meet_bounds_d pairs o m).2) (alg.2.2.2.2.1 d m.1))
      intro a ha b hb
      exact ⟨x,xg,(equal a ha).symm ▸ o.refl x hx,(equal b hb).symm ▸ o.refl x hx⟩
    obtain_dep ⟨H,hh,fh,gh⟩ := rectangles Z alg hf hg (fun f h g k => (equal g k).symm ▸ pos f h)
    exact maxi H hh fh x (gh x xg)
  have up y (hy : M.mem y F) x (hx : M.mem x B) (yx : ent y x S) : M.mem x F := by
    apply add x hx
    intro f h d m eq
    obtain_dep ⟨r,hr,rf,ry⟩ := hf.2.2.2 f h y hy
    have rb := hf.1 r hr
    have rd := (m.2 r rb).mpr ⟨rf,o.trans r y x rb (hf.1 y hy) hx ry yx⟩
    have rz := o.antisymm r z rb alg.2.2.2.1 (eq ▸ rd) (alg.2.2.2.2.1 r rb)
    exact hf.2.1 (rz ▸ hr)
  refine ⟨hf,up,?_,?_⟩
  · intro x hx y hy d m
    obtain ⟨dx,dy⟩ := BooleanZF.meet_bounds_d pairs o m
    refine ⟨fun h => ⟨up d h x hx dx,up d h y hy dy⟩,?_⟩
    rintro ⟨xf,yf⟩
    obtain_dep ⟨r,hr,le⟩ := hf.2.2.2 x xf y yf
    exact up r hr d m.1 ((m.2 r (hf.1 r hr)).mpr le)
  intro x hx n neg
  constructor
  · intro hn h
    obtain_dep ⟨r,hr,rn,rx⟩ := hf.2.2.2 n hn x h
    have rb := hf.1 r hr
    have rz := (neg.2 r rb).mp rn r (BooleanZF.meet_of_le_l pairs o rb hx rx)
    exact hf.2.1 ((o.antisymm r z rb alg.2.2.2.1 rz (alg.2.2.2.2.1 r rb)) ▸ hr)
  intro no
  apply Classical.byContradiction
  intro nn
  apply no
  apply add x hx
  intro f h d m eq
  exact nn (up f h n neg.1 ((neg.adjoint_l pairs o (hf.1 f h) m).mpr
    (eq ▸ o.refl z alg.2.2.2.1)))

theoremₛ joint_in_model : Joint_d pairs := by
  intro w B S z F G hw alg hf hg pos
  obtain_dep ⟨H,hh,fh,gh⟩ := rectangles Z alg hf hg pos
  obtain_dep ⟨U,hu,sub,maxi⟩ := maximal Z hw hh
  exact ⟨U,state_of_maximal Z alg hu maxi,fun x h => sub x (fh x h),fun x h => sub x (gh x h)⟩

def joint : Sentence := ⟨joint_m,joint_m_freeClosed⟩

theoremₛ derives_joint : Derives ZFC joint := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (joint_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (joint_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
