From Stdlib Require Import List BinNat Uint63 PrimString PrimFloat.
From CertiRocq Require Import LambdaANF.term CodegenWasm.LambdaANF_to_Wasm
  CodegenWasm.LambdaANF_to_Wasm_restrictions
  CodegenWasm.LambdaANF_to_Wasm_primints CodegenWasm.LambdaANF_to_Wasm_primfloats.
Import ListNotations SigTNotations.

Local Notation "'I' x" := (Vprim (AstCommon.primInt; x)) (at level 0).
Local Notation "'SVal' x" := (Vprim (AstCommon.primString; x)) (at level 0).
Local Notation "'F' x" := (Vprim (AstCommon.primFloat; x)) (at level 0).

(** Constructor tags in LambdaANF are program-specific. Just as for the
    integer primitives, constrain their ordinals and arities via [cenv].
    The operation semantics below are entirely source-level. *)
Definition ctor_result (cenv : ctor_env) (ord : N) (fields : list val) (v : val) :=
  exists tag, v = Vconstr tag fields /\
    get_ctor_ord cenv tag = compM.Ret ord /\
    get_ctor_arity cenv tag = compM.Ret (List.length fields).

Definition string_result cenv op (vs : list val) (v : val) : Prop :=
  match op, vs with
  | PrimStrings.MaxLength, [] => v = I PrimString.max_length
  | PrimStrings.Length, [SVal x] => v = I (PrimString.length x)
  | PrimStrings.Get, [SVal x; I n] => v = I (PrimString.get x n)
  | PrimStrings.Make, [I n; I c] => v = SVal (PrimString.make n c)
  | PrimStrings.Sub, [SVal x; I i; I n] => v = SVal (PrimString.sub x i n)
  | PrimStrings.Cat, [SVal x; SVal y] => v = SVal (PrimString.cat x y)
  | PrimStrings.Compare, [SVal x; SVal y] =>
      ctor_result cenv (match PrimString.compare x y with
                        | Eq => Eq_ord | Lt => Lt_ord | Gt => Gt_ord end) [] v
  | _, _ => False
  end.

Definition float_result cenv op (vs : list val) (v : val) : Prop :=
  let bool_result (b : bool) := ctor_result cenv (if b then true_ord else false_ord) [] v in
  match op, vs with
  | PrimFloatadd, [F x; F y] => v = F (PrimFloat.add x y)
  | PrimFloatsub, [F x; F y] => v = F (PrimFloat.sub x y)
  | PrimFloatmul, [F x; F y] => v = F (PrimFloat.mul x y)
  | PrimFloatdiv, [F x; F y] => v = F (PrimFloat.div x y)
  | PrimFloatsqrt, [F x] => v = F (PrimFloat.sqrt x)
  | PrimFloatabs, [F x] => v = F (PrimFloat.abs x)
  | PrimFloatopp, [F x] => v = F (PrimFloat.opp x)
  | PrimFloateqb, [F x; F y] => bool_result (PrimFloat.eqb x y)
  | PrimFloatltb, [F x; F y] => bool_result (PrimFloat.ltb x y)
  | PrimFloatleb, [F x; F y] => bool_result (PrimFloat.leb x y)
  | PrimFloatcompare, [F x; F y] =>
      ctor_result cenv (match PrimFloat.compare x y with
                        | PrimFloat.FEq => FEq_ord | PrimFloat.FLt => FLt_ord
                        | PrimFloat.FGt => FGt_ord | PrimFloat.FNotComparable => FNotComparable_ord
                        end) [] v
  | PrimFloatclassify, [F x] =>
      ctor_result cenv (match PrimFloat.classify x with
                        | FloatClass.PNormal => PNormal_ord | FloatClass.NNormal => NNormal_ord
                        | FloatClass.PSubn => PSubn_ord | FloatClass.NSubn => NSubn_ord
                        | FloatClass.PZero => PZero_ord | FloatClass.NZero => NZero_ord
                        | FloatClass.PInf => PInf_ord | FloatClass.NInf => NInf_ord
                        | FloatClass.NaN => NaN_ord end) [] v
  | PrimFloatof_uint63, [I n] => v = F (PrimFloat.of_uint63 n)
  | PrimFloatnormfr_mantissa, [F x] => v = I (PrimFloat.normfr_mantissa x)
  | PrimFloatfrshiftexp, [F x] =>
      let '(r,n) := PrimFloat.frshiftexp x in ctor_result cenv pair_ord [F r; I n] v
  | PrimFloatldshiftexp, [F x; I n] => v = F (PrimFloat.ldshiftexp x n)
  | PrimFloatnext_up, [F x] => v = F (PrimFloat.next_up x)
  | PrimFloatnext_down, [F x] => v = F (PrimFloat.next_down x)
  | _, _ => False
  end.
