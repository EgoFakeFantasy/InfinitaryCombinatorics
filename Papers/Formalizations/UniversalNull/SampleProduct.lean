import Formalizations.UniversalNull.ProductTrials

/-! On a Boolean algebra with dense product rectangles, extend each
pair of two-valued states jointly, then apply the product frequency
bound. Both input panels live on subalgebras with the ambient order. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

local_alias "prod" => M.IsCartesianProduct pairs
variable {N O : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Joins_d / joins_m (F G c W) in M :=
  ⟪∀ i j, kpair_sat_l(c,i,j) → (∀ U, entry_sat_l(i,U,F) → U ⊆ W) ∧
    (∀ V, entry_sat_l(j,V,G) → V ⊆ W)⟫

set_predicate JointVote_d / jointVote_m (A R z F G c W) in M using K₀ :=
  ⟪state_sat_l(A,R,z,W) ∧ Joins_d(F,G,c,W)⟫

set_predicate Tensor_d / tensor_m () bound in M using K₀ :=
  ⟪∀ w A R z X Y J K F G, Formula.satisfies_isOmega_iff(w) →
    algebra_sat_l(A,R,z) → X ⊆ A → Y ⊆ A → product_sat_l(A,R,z,X,Y) →
    panel_sat_l(X,R,z,J,F) → panel_sat_l(Y,R,z,K,G) →
    ∃ N T, Formula.satisfies_isCartesianProduct_iff(N,J,K) ∧
      panel_sat_l(A,R,z,N,T) ∧ (∀ c W, entry_sat_l(c,W,T) → Joins_d(F,G,c,W)) ∧
      ∀ I L H E, trials_sat_l(w,J,I,L) → trials_sat_l(w,K,H,E) →
        positive_sat_l(w,X,z,L,F) → positive_sat_l(w,Y,z,E,G) →
        ∃ P O, trials_sat_l(w,N,P,O) ∧ blocks_sat_l(I,H,P) ∧
          (∀ W, W ∈ O ↔ W ⊆ P ∧ wide_sat_l(L,E,W)) ∧ positive_sat_l(w,A,z,O,T) ∧
          ∀ D, disjoint_sat_l(A,R,z,D) → Formula.satisfies_cardinalLessOrEqual_iff(D,w)⟫
end

theoremₛ pair_panel (hw : M.IsOmega w) (alg : Algebra_d pairs A R z)
    (xa : M.MemberSubset X A) (ya : M.MemberSubset Y A)
    (rect : Product_d pairs A R z X Y)
    (first : Panel_d pairs X R z J F) (second : Panel_d pairs Y R z K G)
    (jk : prod N J K) :
    ∃ T, Panel_d pairs A R z N T ∧ ∀ c W, ent c W T → Joins_d F G c W := by
  obtain_dep ⟨_,_,ff,left⟩ := first
  obtain_dep ⟨_,_,fg,right⟩ := second
  obtainₛ Q,pow := ⟪𝒫(A)⟫
  let η := (((((Definable.nilEnv w).push A).push R).push z).push F).push G
  let φ : BinarySchema 5 := {
    code := closedₛ jointVote_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read c W : φ.denote η c W ↔ JointVote_d pairs A R z F G c W :=
    readₛ jointVote_sat_l pairs Z.1 ((η.push c).push W)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨T,ft,law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := N) (Y := Q) (by
    intro c hc
    obtain_dep ⟨i,hi,j,hj,key⟩ := (jk c).mp hc
    obtain_dep ⟨U,_,iu⟩ := ff.2.2 i hi
    obtain_dep ⟨V,_,jv⟩ := fg.2.2 j hj
    have su := (left i U iu).1
    have sv := (right j V jv).1
    have bu : Base_d M A R z U := ⟨fun x h => xa x (su.1 x h),su.2⟩
    have bv : Base_d M A R z V := ⟨fun y h => ya y (sv.1 y h),sv.2⟩
    obtain_dep ⟨W,sw,uw,vw⟩ := joint_in_model Z w A R z U V hw alg bu bv
      (fun x xu y yv => rect.1 x (su.1 x xu) y (sv.1 y yv)
        (fun e => su.2.1 (e ▸ xu)) (fun e => sv.2.1 (e ▸ yv)))
    refine ⟨W,(pow W).mpr sw.1.1,(read c W).mpr ⟨sw,?_⟩⟩
    intro a b pair
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair key
    exact ⟨fun D ad => (ff.1.2 a U D iu ad) ▸ uw,fun D bd => (fg.1.2 b V D jv bd) ▸ vw⟩)
  have good c W e := (read c W).mp (law c W e)
  exact ⟨T,⟨Q,pow,ft,fun c W e => (good c W e).1⟩,fun c W e => (good c W e).2⟩

theoremₛ tensor_in_model : Tensor_d pairs := by
  intro w A R z X Y J K F G hw alg xa ya rect first second
  obtainₛ N,jk := ⟪J × K⟫ using pairs
  obtain_dep ⟨T,panel,joint⟩ := pair_panel Z hw alg xa ya rect first second jk
  refine ⟨N,T,jk,panel,joint,?_⟩
  intro I L H E left right pos₁ pos₂
  obtain_dep ⟨P,O,trials,blocks,read⟩ := product_trials Z hw left right jk
  have pos : Positive_d pairs w A z O T := by
    intro d hd ne
    obtain_dep ⟨x,hx,y,hy,a,meet,nz,ad⟩ := rect.2 d hd ne
    obtain ⟨ax,ay⟩ := BooleanZF.meet_bounds_d pairs (Birth.order Z alg) meet
    have nonzero b (ab : ent a b R) : b ≠ z := fun eq =>
      nz ((Birth.order Z alg).antisymm a z meet.1 alg.2.2.2.1 (eq ▸ ab) (alg.2.2.2.2.1 a meet.1))
    obtain_dep ⟨n,hn,hf⟩ := pos₁ x hx (nonzero x ax)
    obtain_dep ⟨m,hm,hg⟩ := pos₂ y hy (nonzero y ay)
    apply positive_rectangle Z hw hf hg hn hm left right blocks read
    rintro i hi ⟨U,iu,xu⟩ j hj ⟨V,jv,yv⟩ c key
    obtain_dep ⟨_,_,ft,states⟩ := panel
    obtain_dep ⟨W,_,cw⟩ := ft.2.2 c ((jk c).mpr ⟨i,hi,j,hj,key⟩)
    obtain ⟨uw,vw⟩ := joint c W cw i j key
    have state := states c W cw
    have aw := (state.2.2.1 x (xa x hx) y (ya y hy) a meet).mpr
      ⟨uw U iu x xu,vw V jv y yv⟩
    exact ⟨W,cw,state.2.1 a aw d hd ad⟩
  exact ⟨P,O,trials,blocks,read,pos,chain_in_model Z w A R z N P O T hw alg panel trials pos⟩

def tensor : Sentence := ⟨tensor_m,tensor_m_freeClosed⟩

theoremₛ derives_tensor : Derives ZFC tensor := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (tensor_sat_l I₀ z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (tensor_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
