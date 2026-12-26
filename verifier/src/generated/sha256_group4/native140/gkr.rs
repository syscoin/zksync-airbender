use super::common::{
    dot_eq, draw_field_els_into_after_pow, draw_field_els_into_uninit, draw_single_field_el,
    draw_single_field_el_after_pow, fold_standard_claims, make_eq_poly, read_reduced_field_el,
    verify_final_step_check, verify_sumcheck_rounds, EXT_DEGREE,
};
use super::constants::*;
use verifier_common::errors::ErrorCreator;
use verifier_common::field::baby_bear::base::BabyBearField;
use verifier_common::field::baby_bear::ext6::BabyBearExt6;
use verifier_common::field::FieldExtension;
use verifier_common::field::{Field, PrimeField};
use verifier_common::field_ops;
use verifier_common::gkr::SimpleGateType;
use verifier_common::gkr::{GKRVerifierOutput, LayerState};
use verifier_common::lazy_vec::LazyVec;
use verifier_common::non_determinism_source::NonDeterminismSource;
use verifier_common::structs::CommitBuf;
use verifier_common::whir::read_and_verify_pow;
use verifier_common::GKRExternalChallenges;
#[inline(always)]
unsafe fn layer_0_compute_claim(
    output_claims: &[BabyBearExt6; 539usize],
    batch_base: BabyBearExt6,
) -> BabyBearExt6 {
    const DESCS: [(usize, usize, usize); 285usize] = [
        (1usize, 0usize, 0usize),
        (1usize, 1usize, 0usize),
        (1usize, 2usize, 0usize),
        (1usize, 3usize, 0usize),
        (1usize, 4usize, 0usize),
        (1usize, 5usize, 0usize),
        (1usize, 6usize, 0usize),
        (1usize, 7usize, 0usize),
        (1usize, 8usize, 0usize),
        (1usize, 9usize, 0usize),
        (1usize, 10usize, 0usize),
        (1usize, 11usize, 0usize),
        (1usize, 12usize, 0usize),
        (1usize, 13usize, 0usize),
        (1usize, 14usize, 0usize),
        (1usize, 15usize, 0usize),
        (1usize, 16usize, 0usize),
        (1usize, 17usize, 0usize),
        (1usize, 18usize, 0usize),
        (1usize, 19usize, 0usize),
        (1usize, 20usize, 0usize),
        (1usize, 21usize, 0usize),
        (1usize, 22usize, 0usize),
        (1usize, 23usize, 0usize),
        (1usize, 24usize, 0usize),
        (1usize, 25usize, 0usize),
        (1usize, 26usize, 0usize),
        (1usize, 27usize, 0usize),
        (1usize, 28usize, 0usize),
        (2usize, 29usize, 30usize),
        (2usize, 31usize, 32usize),
        (2usize, 33usize, 34usize),
        (2usize, 35usize, 36usize),
        (2usize, 37usize, 38usize),
        (2usize, 39usize, 40usize),
        (2usize, 41usize, 42usize),
        (2usize, 43usize, 44usize),
        (2usize, 45usize, 46usize),
        (2usize, 47usize, 48usize),
        (2usize, 49usize, 50usize),
        (2usize, 51usize, 52usize),
        (2usize, 53usize, 54usize),
        (2usize, 55usize, 56usize),
        (2usize, 57usize, 58usize),
        (2usize, 59usize, 60usize),
        (2usize, 61usize, 62usize),
        (1usize, 63usize, 0usize),
        (2usize, 64usize, 65usize),
        (2usize, 66usize, 67usize),
        (2usize, 68usize, 69usize),
        (2usize, 70usize, 71usize),
        (2usize, 72usize, 73usize),
        (2usize, 74usize, 75usize),
        (2usize, 76usize, 77usize),
        (2usize, 78usize, 79usize),
        (2usize, 80usize, 81usize),
        (2usize, 82usize, 83usize),
        (2usize, 84usize, 85usize),
        (2usize, 86usize, 87usize),
        (2usize, 88usize, 89usize),
        (2usize, 90usize, 91usize),
        (2usize, 92usize, 93usize),
        (2usize, 94usize, 95usize),
        (2usize, 96usize, 97usize),
        (2usize, 98usize, 99usize),
        (2usize, 100usize, 101usize),
        (2usize, 102usize, 103usize),
        (2usize, 104usize, 105usize),
        (2usize, 106usize, 107usize),
        (2usize, 108usize, 109usize),
        (2usize, 110usize, 111usize),
        (2usize, 112usize, 113usize),
        (2usize, 114usize, 115usize),
        (2usize, 116usize, 117usize),
        (2usize, 118usize, 119usize),
        (2usize, 120usize, 121usize),
        (2usize, 122usize, 123usize),
        (2usize, 124usize, 125usize),
        (2usize, 126usize, 127usize),
        (2usize, 128usize, 129usize),
        (2usize, 130usize, 131usize),
        (2usize, 132usize, 133usize),
        (2usize, 134usize, 135usize),
        (2usize, 136usize, 137usize),
        (2usize, 138usize, 139usize),
        (2usize, 140usize, 141usize),
        (2usize, 142usize, 143usize),
        (2usize, 144usize, 145usize),
        (2usize, 146usize, 147usize),
        (2usize, 148usize, 149usize),
        (2usize, 150usize, 151usize),
        (2usize, 152usize, 153usize),
        (2usize, 154usize, 155usize),
        (2usize, 156usize, 157usize),
        (2usize, 158usize, 159usize),
        (2usize, 160usize, 161usize),
        (2usize, 162usize, 163usize),
        (2usize, 164usize, 165usize),
        (2usize, 166usize, 167usize),
        (2usize, 168usize, 169usize),
        (2usize, 170usize, 171usize),
        (2usize, 172usize, 173usize),
        (2usize, 174usize, 175usize),
        (2usize, 176usize, 177usize),
        (2usize, 178usize, 179usize),
        (2usize, 180usize, 181usize),
        (2usize, 182usize, 183usize),
        (2usize, 184usize, 185usize),
        (2usize, 186usize, 187usize),
        (2usize, 188usize, 189usize),
        (2usize, 190usize, 191usize),
        (2usize, 192usize, 193usize),
        (2usize, 194usize, 195usize),
        (2usize, 196usize, 197usize),
        (2usize, 198usize, 199usize),
        (2usize, 200usize, 201usize),
        (2usize, 202usize, 203usize),
        (2usize, 204usize, 205usize),
        (2usize, 206usize, 207usize),
        (2usize, 208usize, 209usize),
        (2usize, 210usize, 211usize),
        (2usize, 212usize, 213usize),
        (2usize, 214usize, 215usize),
        (2usize, 216usize, 217usize),
        (2usize, 218usize, 219usize),
        (2usize, 220usize, 221usize),
        (2usize, 222usize, 223usize),
        (2usize, 224usize, 225usize),
        (2usize, 226usize, 227usize),
        (2usize, 228usize, 229usize),
        (2usize, 230usize, 231usize),
        (2usize, 232usize, 233usize),
        (2usize, 234usize, 235usize),
        (2usize, 236usize, 237usize),
        (2usize, 238usize, 239usize),
        (2usize, 240usize, 241usize),
        (2usize, 242usize, 243usize),
        (2usize, 244usize, 245usize),
        (2usize, 246usize, 247usize),
        (2usize, 248usize, 249usize),
        (2usize, 250usize, 251usize),
        (2usize, 252usize, 253usize),
        (2usize, 254usize, 255usize),
        (2usize, 256usize, 257usize),
        (2usize, 258usize, 259usize),
        (2usize, 260usize, 261usize),
        (2usize, 262usize, 263usize),
        (2usize, 264usize, 265usize),
        (2usize, 266usize, 267usize),
        (2usize, 268usize, 269usize),
        (2usize, 270usize, 271usize),
        (2usize, 272usize, 273usize),
        (2usize, 274usize, 275usize),
        (2usize, 276usize, 277usize),
        (2usize, 278usize, 279usize),
        (2usize, 280usize, 281usize),
        (2usize, 282usize, 283usize),
        (2usize, 284usize, 285usize),
        (2usize, 286usize, 287usize),
        (2usize, 288usize, 289usize),
        (2usize, 290usize, 291usize),
        (2usize, 292usize, 293usize),
        (2usize, 294usize, 295usize),
        (2usize, 296usize, 297usize),
        (2usize, 298usize, 299usize),
        (2usize, 300usize, 301usize),
        (2usize, 302usize, 303usize),
        (2usize, 304usize, 305usize),
        (2usize, 306usize, 307usize),
        (2usize, 308usize, 309usize),
        (2usize, 310usize, 311usize),
        (2usize, 312usize, 313usize),
        (2usize, 314usize, 315usize),
        (2usize, 316usize, 317usize),
        (2usize, 318usize, 319usize),
        (2usize, 320usize, 321usize),
        (2usize, 322usize, 323usize),
        (2usize, 324usize, 325usize),
        (2usize, 326usize, 327usize),
        (2usize, 328usize, 329usize),
        (2usize, 330usize, 331usize),
        (2usize, 332usize, 333usize),
        (2usize, 334usize, 335usize),
        (2usize, 336usize, 337usize),
        (2usize, 338usize, 339usize),
        (2usize, 340usize, 341usize),
        (2usize, 342usize, 343usize),
        (2usize, 344usize, 345usize),
        (2usize, 346usize, 347usize),
        (2usize, 348usize, 349usize),
        (2usize, 350usize, 351usize),
        (2usize, 352usize, 353usize),
        (2usize, 354usize, 355usize),
        (2usize, 356usize, 357usize),
        (2usize, 358usize, 359usize),
        (2usize, 360usize, 361usize),
        (2usize, 362usize, 363usize),
        (2usize, 364usize, 365usize),
        (2usize, 366usize, 367usize),
        (2usize, 368usize, 369usize),
        (2usize, 370usize, 371usize),
        (2usize, 372usize, 373usize),
        (2usize, 374usize, 375usize),
        (2usize, 376usize, 377usize),
        (2usize, 378usize, 379usize),
        (2usize, 380usize, 381usize),
        (2usize, 382usize, 383usize),
        (2usize, 384usize, 385usize),
        (2usize, 386usize, 387usize),
        (2usize, 388usize, 389usize),
        (2usize, 390usize, 391usize),
        (2usize, 392usize, 393usize),
        (2usize, 394usize, 395usize),
        (2usize, 396usize, 397usize),
        (2usize, 398usize, 399usize),
        (2usize, 400usize, 401usize),
        (2usize, 402usize, 403usize),
        (2usize, 404usize, 405usize),
        (2usize, 406usize, 407usize),
        (2usize, 408usize, 409usize),
        (2usize, 410usize, 411usize),
        (2usize, 412usize, 413usize),
        (2usize, 414usize, 415usize),
        (2usize, 416usize, 417usize),
        (2usize, 418usize, 419usize),
        (2usize, 420usize, 421usize),
        (2usize, 422usize, 423usize),
        (2usize, 424usize, 425usize),
        (2usize, 426usize, 427usize),
        (2usize, 428usize, 429usize),
        (2usize, 430usize, 431usize),
        (2usize, 432usize, 433usize),
        (2usize, 434usize, 435usize),
        (2usize, 436usize, 437usize),
        (2usize, 438usize, 439usize),
        (2usize, 440usize, 441usize),
        (2usize, 442usize, 443usize),
        (2usize, 444usize, 445usize),
        (2usize, 446usize, 447usize),
        (2usize, 448usize, 449usize),
        (2usize, 450usize, 451usize),
        (2usize, 452usize, 453usize),
        (2usize, 454usize, 455usize),
        (2usize, 456usize, 457usize),
        (2usize, 458usize, 459usize),
        (2usize, 460usize, 461usize),
        (2usize, 462usize, 463usize),
        (2usize, 464usize, 465usize),
        (2usize, 466usize, 467usize),
        (2usize, 468usize, 469usize),
        (2usize, 470usize, 471usize),
        (2usize, 472usize, 473usize),
        (2usize, 474usize, 475usize),
        (2usize, 476usize, 477usize),
        (2usize, 478usize, 479usize),
        (2usize, 480usize, 481usize),
        (2usize, 482usize, 483usize),
        (2usize, 484usize, 485usize),
        (2usize, 486usize, 487usize),
        (2usize, 488usize, 489usize),
        (2usize, 490usize, 491usize),
        (2usize, 492usize, 493usize),
        (2usize, 494usize, 495usize),
        (2usize, 496usize, 497usize),
        (2usize, 498usize, 499usize),
        (2usize, 500usize, 501usize),
        (2usize, 502usize, 503usize),
        (2usize, 504usize, 505usize),
        (2usize, 506usize, 507usize),
        (2usize, 508usize, 509usize),
        (2usize, 510usize, 511usize),
        (2usize, 512usize, 513usize),
        (2usize, 514usize, 515usize),
        (2usize, 516usize, 517usize),
        (2usize, 518usize, 519usize),
        (2usize, 520usize, 521usize),
        (2usize, 522usize, 523usize),
        (2usize, 524usize, 525usize),
        (2usize, 526usize, 527usize),
        (2usize, 528usize, 529usize),
        (2usize, 530usize, 531usize),
        (2usize, 532usize, 533usize),
        (2usize, 534usize, 535usize),
        (2usize, 536usize, 537usize),
        (1usize, 538usize, 0usize),
    ];
    super::common::compute_claim(output_claims, &DESCS, batch_base)
}
#[inline(always)]
#[allow(unused_mut)]
#[allow(clippy::too_many_arguments, clippy::needless_range_loop)]
unsafe fn layer_0_final_step_accumulator(
    evals: &[[BabyBearExt6; 1]],
    batch_base: BabyBearExt6,
    lookup_additive_challenge: BabyBearExt6,
    lookup_alpha: BabyBearExt6,
    _linearization_challenges: &[BabyBearExt6],
    _permutation_argument_additive_part: BabyBearExt6,
    _address_high_bits_shift: u32,
    _inits_and_teardowns_top_bits: &[u32],
) -> [BabyBearExt6; 2] {
    let mut acc = [BabyBearExt6::ZERO; 2];
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(327usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(327usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(327usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(326usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(326usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(326usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(325usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(325usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(325usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(324usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(324usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(324usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(323usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(323usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(323usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(322usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(322usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(322usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(321usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(321usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(321usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(320usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(320usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(320usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(319usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(319usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(319usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(318usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(318usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(318usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(317usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(317usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(317usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(316usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(316usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(316usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(315usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(315usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(315usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(314usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(314usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(314usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(313usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(313usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(313usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(312usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(312usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(312usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(311usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(311usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(311usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(310usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(310usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(310usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(309usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(309usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(309usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(308usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(308usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(308usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(307usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(307usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(307usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(306usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(306usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(306usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(305usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(305usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(305usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(304usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(304usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(304usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(303usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(303usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(303usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(302usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(302usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(302usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(301usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(301usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(301usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(52usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(52usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(52usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(49usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(49usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(49usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(48usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(48usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(48usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(47usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(47usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(47usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(46usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(46usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(46usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(45usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(45usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(45usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(44usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(44usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(44usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(43usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(43usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(43usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(42usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(42usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(42usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(41usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(41usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(41usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(40usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(40usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(40usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(39usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(39usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(39usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(38usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(38usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(38usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(37usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(37usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(37usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(36usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(36usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(36usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(35usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(35usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(35usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(34usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(34usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(34usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(33usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(33usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(33usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(32usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(32usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(32usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(31usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(31usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(31usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(30usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(30usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(30usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(29usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(29usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(29usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(28usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(28usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(28usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(27usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(27usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(27usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(26usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(26usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(26usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(25usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(25usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(25usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(24usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(24usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(24usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(23usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(23usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(23usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(22usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(22usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(22usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(21usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(21usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(21usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(20usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(20usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(20usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(19usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(19usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(19usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(18usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(18usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(18usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(15usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(15usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(15usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(14usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(14usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(14usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(13usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(13usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(13usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(12usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(12usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(12usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(11usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(11usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(11usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(10usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(10usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(10usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(9usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(9usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(9usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(8usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(8usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(8usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(7usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(7usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(7usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(6usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(6usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(6usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(5usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(5usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(5usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(4usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(4usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(4usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(3usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(3usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(3usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(2usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(2usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(2usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(1usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(1usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(1usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(0usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(0usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(0usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(114usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(430usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(113usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(429usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(98usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(426usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(97usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(425usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(82usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(422usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(81usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(421usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(66usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(418usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(65usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(417usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(428usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(414usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(427usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(413usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(424usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(410usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(423usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(409usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(420usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(406usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(419usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(405usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(416usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(402usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(415usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(401usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(412usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(398usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(411usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(397usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(408usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(394usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(407usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(393usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(404usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(390usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(403usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(389usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(400usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(386usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(399usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(385usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(396usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(382usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(395usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(381usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(392usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(378usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(391usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(377usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(388usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(374usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(387usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(373usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(384usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(370usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(383usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(369usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(160usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(364usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(159usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(363usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(206usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(360usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(205usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(359usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(252usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(356usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(251usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(355usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(298usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(352usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(297usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(351usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(156usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(348usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(155usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(347usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(202usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(344usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(201usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(343usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(248usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(340usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(247usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(339usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(294usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(336usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(293usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(335usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(290usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(298usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(299usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(300usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(334usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(289usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(297usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(299usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(333usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(262usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(288usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(290usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(294usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(295usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(296usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(261usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(287usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(289usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(293usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(295usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(256usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(268usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(278usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(290usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(291usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(292usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(350usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(380usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(255usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(267usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(277usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(289usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(291usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(349usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(379usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(281usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(282usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(285usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(286usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(288usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(279usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(280usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(283usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(284usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(287usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(160usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(271usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(272usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(275usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(276usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744831011u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(278usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(159usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(269usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(270usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(273usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(274usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744831011u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(277usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(265usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(266usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(268usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(263usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(264usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(267usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(259usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(260usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(262usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(257usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(258usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(261usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(0usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402525549u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(1usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073648376u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(2usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1879001746u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(3usize)[j],
                    &BabyBearField::from_reduced_raw_repr(805200634u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(4usize)[j],
                    &BabyBearField::from_reduced_raw_repr(805286682u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(5usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1878983218u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(6usize)[j],
                    &BabyBearField::from_reduced_raw_repr(670984139u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(7usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268424446u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(8usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073696376u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(9usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1342097302u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(10usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1878939282u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(11usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536861948u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(12usize)[j],
                    &BabyBearField::from_reduced_raw_repr(805277594u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(13usize)[j],
                    &BabyBearField::from_reduced_raw_repr(2013209025u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(14usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402576301u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(15usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939415721u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(256usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(0usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402533229u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(1usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1878996402u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(2usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1342108598u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(3usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1207827687u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(4usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1342088918u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(5usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402578445u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(6usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939454313u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(7usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402630573u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(8usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536863772u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(9usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1207935239u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(10usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073697240u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(11usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536783292u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(12usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402550125u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(13usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402592045u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(14usize)[j],
                    &BabyBearField::from_reduced_raw_repr(671087531u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(15usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536804860u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(255usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(244usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(252usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(253usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(254usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(338usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(243usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(251usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(253usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(337usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(216usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(242usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(244usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(248usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(249usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(250usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(215usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(241usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(243usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(247usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(249usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(210usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(222usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(232usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(244usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(245usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(246usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(354usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(376usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(209usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(221usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(231usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(243usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(245usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(353usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(375usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(235usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(236usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(239usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(240usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(242usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(233usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(234usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(237usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(238usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(241usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(225usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(226usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(229usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(230usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744831011u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(232usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(350usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(223usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(224usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(227usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(228usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744831011u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(231usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(349usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(219usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(220usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(222usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(217usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(218usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(221usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(213usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(214usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(216usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(211usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(212usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(215usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(0usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476295749u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(1usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744750595u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(2usize)[j],
                    &BabyBearField::from_reduced_raw_repr(671068875u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(3usize)[j],
                    &BabyBearField::from_reduced_raw_repr(2013180801u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(4usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476386405u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(5usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476344389u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(6usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744734339u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(7usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476391301u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(8usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268393310u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(9usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134146863u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(10usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744724355u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(11usize)[j],
                    &BabyBearField::from_reduced_raw_repr(805173082u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(12usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1610591284u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(13usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1878998162u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(14usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536798396u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(15usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073637528u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(210usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(0usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134080207u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(1usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402581837u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(2usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134144687u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(3usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134214095u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(4usize)[j],
                    &BabyBearField::from_reduced_raw_repr(671002475u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(5usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744737699u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(6usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744808739u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(7usize)[j],
                    &BabyBearField::from_reduced_raw_repr(2013211681u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(8usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268375390u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(9usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1878938322u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(10usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939447945u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(11usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1610583508u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(12usize)[j],
                    &BabyBearField::from_reduced_raw_repr(2013200769u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(13usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939413609u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(14usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1342111702u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(15usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1342087734u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(209usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(198usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(206usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(207usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(208usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(342usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(197usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(205usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(207usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(341usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(170usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(196usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(198usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(202usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(203usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(204usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(169usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(195usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(197usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(201usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(203usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(164usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(176usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(186usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(198usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(199usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(200usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(358usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(372usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(163usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(175usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(185usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(197usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(199usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(357usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(371usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(189usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(190usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(193usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(194usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(196usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(187usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(188usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(191usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(192usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(195usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(179usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(180usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(183usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(184usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744831011u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(186usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(354usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(177usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(178usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(181usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(182usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744831011u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(185usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(353usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(173usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(174usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(176usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(171usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(172usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(175usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(167usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(168usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(170usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(165usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(166usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(169usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(0usize)[j],
                    &BabyBearField::from_reduced_raw_repr(805244538u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(1usize)[j],
                    &BabyBearField::from_reduced_raw_repr(2013216801u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(2usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744820355u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(3usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1342106902u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(4usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402522253u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(5usize)[j],
                    &BabyBearField::from_reduced_raw_repr(671047979u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(6usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1878956338u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(7usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1342060598u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(8usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476369829u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(9usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744765795u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(10usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744738659u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(11usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1878930994u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(12usize)[j],
                    &BabyBearField::from_reduced_raw_repr(671072139u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(13usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402610125u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(14usize)[j],
                    &BabyBearField::from_reduced_raw_repr(2013200033u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(15usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073652088u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(164usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(0usize)[j],
                    &BabyBearField::from_reduced_raw_repr(805268922u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(1usize)[j],
                    &BabyBearField::from_reduced_raw_repr(805296570u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(2usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536821212u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(3usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939426889u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(4usize)[j],
                    &BabyBearField::from_reduced_raw_repr(671049579u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(5usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536798460u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(6usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1878939826u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(7usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1610533396u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(8usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744812323u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(9usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536865052u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(10usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1207903687u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(11usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1207956199u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(12usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939465097u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(13usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073648824u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(14usize)[j],
                    &BabyBearField::from_reduced_raw_repr(2013211617u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(15usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476335525u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(163usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(152usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(160usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(161usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(162usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(346usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(151usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(159usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(161usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(345usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(124usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(150usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(152usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(156usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(157usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(158usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(123usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(149usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(151usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(155usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(157usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(118usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(130usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(140usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(152usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(153usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(154usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(362usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(368usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(117usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(129usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(139usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(151usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(153usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(361usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(367usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(143usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(144usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(147usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(148usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(150usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(141usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(142usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(145usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(146usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(149usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(133usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(134usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(137usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(138usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744831011u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(140usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(358usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(131usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(132usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(135usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(136usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744831011u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(139usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(357usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(127usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(128usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(130usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(125usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(126usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(129usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(121usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(122usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(124usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(119usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(120usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(123usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(0usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402616845u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(1usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134186415u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(2usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476277029u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(3usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073679160u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(4usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134092879u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(5usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134192655u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(6usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073658680u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(7usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536762300u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(8usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1207937863u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(9usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1610557556u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(10usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134128847u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(11usize)[j],
                    &BabyBearField::from_reduced_raw_repr(670974187u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(12usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402639181u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(13usize)[j],
                    &BabyBearField::from_reduced_raw_repr(671057451u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(14usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073678168u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(15usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073662776u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(118usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(0usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073715832u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(1usize)[j],
                    &BabyBearField::from_reduced_raw_repr(2013159777u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(2usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1878955026u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(3usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744779427u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(4usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476337253u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(5usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1342153014u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(6usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476350597u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(7usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744823939u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(8usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134211983u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(9usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073678840u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(10usize)[j],
                    &BabyBearField::from_reduced_raw_repr(805179322u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(11usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536744156u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(12usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1342071830u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(13usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939517161u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(14usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134146223u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(15usize)[j],
                    &BabyBearField::from_reduced_raw_repr(670948843u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(117usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(106usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(112usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(114usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(115usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(116usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(380usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(416usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(105usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(111usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(113usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(115usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(379usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(415usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(109usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(110usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(112usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(107usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(108usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(111usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(103usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(104usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(106usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(101usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(102usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(105usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(90usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(96usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(98usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(99usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(100usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(376usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(412usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(89usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(95usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(97usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(99usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(375usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(411usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(93usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(94usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(96usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(91usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(92usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(95usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(87usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(88usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(90usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(85usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(86usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(89usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(74usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(80usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(82usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(83usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(84usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(372usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(408usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(73usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(79usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(81usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(83usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(371usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(407usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(77usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(78usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(80usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(75usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(76usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(79usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(71usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(72usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(74usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(69usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(70usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(73usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(58usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(64usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(66usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(67usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(68usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(368usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(404usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(57usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(63usize)[j]);
                field_ops::sub_assign(&mut val, &evals.get_unchecked(65usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(67usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744970275u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(367usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(403usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(61usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(62usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(64usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(59usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(60usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(63usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(55usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(56usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(58usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(53usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(54usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(57usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(52usize)[j],
                    );
                }
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val =
                    BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(1744830467u32));
                {
                    let mut inner = evals.get_unchecked(51usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(50usize)[j],
                    );
                }
                field_ops::add_assign(&mut val, &evals.get_unchecked(52usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(52usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(50usize)[j],
                    );
                }
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::sub_assign(&mut val, &evals.get_unchecked(24usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(25usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476395013u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(26usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939524105u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(27usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1879048210u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(28usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744830499u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(29usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476395077u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(30usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939524233u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(31usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1879048466u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(32usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744831011u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(33usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476396101u32),
                );
                field_ops::add_assign(&mut val, &evals.get_unchecked(40usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(41usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536870908u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(42usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073741816u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(43usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134217711u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(44usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268435422u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(45usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536870844u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(46usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073741688u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(47usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134217455u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(48usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(49usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536869820u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(50usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(332usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939526281u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(366usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073739640u32),
                );
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(34usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(35usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536870908u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(36usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073741816u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(37usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134217711u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(38usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268435422u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(39usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536870844u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(40usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073741688u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(41usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134217455u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(42usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(43usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536869820u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(44usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073739640u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(45usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134213359u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(46usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268426718u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(47usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536853436u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(48usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073706872u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(49usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134147823u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(365usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(18usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(19usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536870908u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(20usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073741816u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(21usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134217711u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(22usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268435422u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(23usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536870844u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(24usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073741688u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(25usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134217455u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(26usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268434910u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(27usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536869820u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(28usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073739640u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(29usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134213359u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(30usize)[j],
                    &BabyBearField::from_reduced_raw_repr(268426718u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(31usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536853436u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(32usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073706872u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(33usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134147823u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(331usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(366usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(17usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(433usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939524233u32),
                );
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(332usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(16usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(433usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939524233u32),
                );
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(1usize)[j]);
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(2usize)[j],
                    &BabyBearField::from_reduced_raw_repr(536870908u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(3usize)[j],
                    &BabyBearField::from_reduced_raw_repr(805306362u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(4usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1073741816u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(5usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1342177270u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(6usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1610612724u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(7usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1879048178u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(8usize)[j],
                    &BabyBearField::from_reduced_raw_repr(134217711u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(9usize)[j],
                    &BabyBearField::from_reduced_raw_repr(402653165u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(10usize)[j],
                    &BabyBearField::from_reduced_raw_repr(671088619u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(11usize)[j],
                    &BabyBearField::from_reduced_raw_repr(939524073u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(12usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1207959527u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(13usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1476394981u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(14usize)[j],
                    &BabyBearField::from_reduced_raw_repr(1744830435u32),
                );
                field_ops::add_assign_product_with_base(
                    &mut val,
                    &evals.get_unchecked(15usize)[j],
                    &BabyBearField::from_reduced_raw_repr(2013265889u32),
                );
                field_ops::sub_assign(&mut val, &evals.get_unchecked(431usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val =
                    BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(1744830467u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(0usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(1usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(2usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(3usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(4usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(5usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(6usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(7usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(8usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(9usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(10usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(11usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(12usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(13usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(14usize)[j]);
                field_ops::add_assign(&mut val, &evals.get_unchecked(15usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                field_ops::add_assign(&mut val, &evals.get_unchecked(432usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            let val = {
                let mut val = BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(0u32));
                {
                    let mut inner = evals.get_unchecked(433usize)[j];
                    field_ops::add_assign_product(
                        &mut val,
                        &inner,
                        &evals.get_unchecked(433usize)[j],
                    );
                }
                field_ops::sub_assign(&mut val, &evals.get_unchecked(433usize)[j]);
                val
            };
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        for j in 0..1 {
            const VAL_COLS: [(usize, usize); 4usize] = [
                (1879048178usize, 0usize),
                (0usize, 1usize),
                (1879048178usize, 0usize),
                (0usize, 1usize),
            ];
            const VAL_VL_TERMS: [(usize, usize); 2usize] =
                [(300usize, 268435454usize), (300usize, 268435454usize)];
            let mut val =
                super::common::eval_vector_lookup(evals, lookup_alpha, &VAL_COLS, &VAL_VL_TERMS, j);
            {
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }
        }
    }
    {
        const SIMPLE_GATES: [(SimpleGateType, [usize; 4]); 284usize] = [
            (SimpleGateType::Copy, [433usize, 0usize, 0usize, 0usize]),
            (
                SimpleGateType::Product,
                [436usize, 437usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [438usize, 439usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [440usize, 441usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [442usize, 443usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [444usize, 445usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [446usize, 447usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [448usize, 449usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [450usize, 451usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [452usize, 453usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [454usize, 455usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [456usize, 457usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [458usize, 459usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [460usize, 461usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [462usize, 463usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [464usize, 465usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [466usize, 467usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [468usize, 469usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [470usize, 471usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [472usize, 473usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [474usize, 475usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [476usize, 477usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [478usize, 479usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [480usize, 481usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [482usize, 483usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [484usize, 485usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [486usize, 487usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [488usize, 489usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::Product,
                [490usize, 491usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupWithSetup,
                [16usize, 328usize, 434usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [17usize, 65usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [66usize, 81usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [82usize, 97usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [98usize, 113usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [114usize, 151usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [152usize, 155usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [156usize, 159usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [160usize, 197usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [198usize, 201usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [202usize, 205usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [206usize, 243usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [244usize, 247usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [248usize, 251usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [252usize, 289usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [290usize, 293usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [294usize, 297usize, 0usize, 0usize],
            ),
            (SimpleGateType::Copy, [298usize, 0usize, 0usize, 0usize]),
            (
                SimpleGateType::LookupWithSetup,
                [492usize, 329usize, 435usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [493usize, 494usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [495usize, 496usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [497usize, 498usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [499usize, 500usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [501usize, 502usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [503usize, 504usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [505usize, 506usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [507usize, 508usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [509usize, 510usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [511usize, 512usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [513usize, 514usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [515usize, 516usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [517usize, 518usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [519usize, 520usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [521usize, 522usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [523usize, 524usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [525usize, 526usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [527usize, 528usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [529usize, 530usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [531usize, 532usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [533usize, 534usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [535usize, 536usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [537usize, 538usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [539usize, 540usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [541usize, 542usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [543usize, 544usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [545usize, 546usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [547usize, 548usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupWithSetup,
                [549usize, 330usize, 550usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [551usize, 552usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [553usize, 554usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [555usize, 556usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [557usize, 558usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [559usize, 560usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [561usize, 562usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [563usize, 564usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [565usize, 566usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [567usize, 568usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [569usize, 570usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [571usize, 572usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [573usize, 574usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [575usize, 576usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [577usize, 578usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [579usize, 580usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [581usize, 582usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [583usize, 584usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [585usize, 586usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [587usize, 588usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [589usize, 590usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [591usize, 592usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [593usize, 594usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [595usize, 596usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [597usize, 598usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [599usize, 600usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [601usize, 602usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [603usize, 604usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [605usize, 606usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [607usize, 608usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [609usize, 610usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [611usize, 612usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [613usize, 614usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [615usize, 616usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [617usize, 618usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [619usize, 620usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [621usize, 622usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [623usize, 624usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [625usize, 626usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [627usize, 628usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [629usize, 630usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [631usize, 632usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [633usize, 634usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [635usize, 636usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [637usize, 638usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [639usize, 640usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [641usize, 642usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [643usize, 644usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [645usize, 646usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [647usize, 648usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [649usize, 650usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [651usize, 652usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [653usize, 654usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [655usize, 656usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [657usize, 658usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [659usize, 660usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [661usize, 662usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [663usize, 664usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [665usize, 666usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [667usize, 668usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [669usize, 670usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [671usize, 672usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [673usize, 674usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [675usize, 676usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [677usize, 678usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [679usize, 680usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [681usize, 682usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [683usize, 684usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [685usize, 686usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [687usize, 688usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [689usize, 690usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [691usize, 692usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [693usize, 694usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [695usize, 696usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [697usize, 698usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [699usize, 700usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [701usize, 702usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [703usize, 704usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [705usize, 706usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [707usize, 708usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [709usize, 710usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [711usize, 712usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [713usize, 714usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [715usize, 716usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [717usize, 718usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [719usize, 720usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [721usize, 722usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [723usize, 724usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [725usize, 726usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [727usize, 728usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [729usize, 730usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [731usize, 732usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [733usize, 734usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [735usize, 736usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [737usize, 738usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [739usize, 740usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [741usize, 742usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [743usize, 744usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [745usize, 746usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [747usize, 748usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [749usize, 750usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [751usize, 752usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [753usize, 754usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [755usize, 756usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [757usize, 758usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [759usize, 760usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [761usize, 762usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [763usize, 764usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [765usize, 766usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [767usize, 768usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [769usize, 770usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [771usize, 772usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [773usize, 774usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [775usize, 776usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [777usize, 778usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [779usize, 780usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [781usize, 782usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [783usize, 784usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [785usize, 786usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [787usize, 788usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [789usize, 790usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [791usize, 792usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [793usize, 794usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [795usize, 796usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [797usize, 798usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [799usize, 800usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [801usize, 802usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [803usize, 804usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [805usize, 806usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [807usize, 808usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [809usize, 810usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [811usize, 812usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [813usize, 814usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [815usize, 816usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [817usize, 818usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [819usize, 820usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [821usize, 822usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [823usize, 824usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [825usize, 826usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [827usize, 828usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [829usize, 830usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [831usize, 832usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [833usize, 834usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [835usize, 836usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [837usize, 838usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [839usize, 840usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [841usize, 842usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [843usize, 844usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [845usize, 846usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [847usize, 848usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [849usize, 850usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [851usize, 852usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [853usize, 854usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [855usize, 856usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [857usize, 858usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [859usize, 860usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [861usize, 862usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [863usize, 864usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [865usize, 866usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [867usize, 868usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [869usize, 870usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [871usize, 872usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [873usize, 874usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [875usize, 876usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [877usize, 878usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [879usize, 880usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [881usize, 882usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [883usize, 884usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [885usize, 886usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [887usize, 888usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [889usize, 890usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [891usize, 892usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [893usize, 894usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [895usize, 896usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [897usize, 898usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [899usize, 900usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [901usize, 902usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [903usize, 904usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [905usize, 906usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [907usize, 908usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [909usize, 910usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [911usize, 912usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [913usize, 914usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [915usize, 916usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [917usize, 918usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [919usize, 920usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [921usize, 922usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [923usize, 924usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [925usize, 926usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [927usize, 928usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [929usize, 930usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [931usize, 932usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [933usize, 934usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [935usize, 936usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [937usize, 938usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [939usize, 940usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [941usize, 942usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [943usize, 944usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [945usize, 946usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [947usize, 948usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [949usize, 950usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [951usize, 952usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [953usize, 954usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [955usize, 956usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [957usize, 958usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [959usize, 960usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [961usize, 962usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupInitialPair,
                [963usize, 964usize, 0usize, 0usize],
            ),
        ];
        let mut _sg = 284usize;
        while _sg > 0 {
            _sg -= 1;
            let (gt, idx) = unsafe { *SIMPLE_GATES.get_unchecked(_sg) };
            match gt {
                SimpleGateType::Copy => {
                    for j in 0..1 {
                        let val = evals.get_unchecked(idx[0])[j];
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::Product => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vb = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vb);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::MaskToIdentity => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let mask_val = evals.get_unchecked(idx[1])[j];
                        field_ops::sub_assign_base(&mut val, &BabyBearField::ONE);
                        field_ops::mul_assign(&mut val, &mask_val);
                        field_ops::add_assign_base(&mut val, &BabyBearField::ONE);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::UnbalancedProduct => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vi = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vi);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialPair => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        let mut num = bg;
                        field_ops::add_assign(&mut num, &dg);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupWithSetup => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[2])[j];
                        let mut cb = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        field_ops::mul_assign(&mut cb, &bg);
                        let mut num = dg;
                        field_ops::sub_assign(&mut num, &cb);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupUnbalanced => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let mut r_g = evals.get_unchecked(idx[2])[j];
                        field_ops::add_assign(&mut r_g, &lookup_additive_challenge);
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &r_g);
                        field_ops::add_assign(&mut num, &b_val);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &r_g);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupAggregatePair => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let d_val = evals.get_unchecked(idx[3])[j];
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &d_val);
                        let mut cb_tmp = c_val;
                        field_ops::mul_assign(&mut cb_tmp, &b_val);
                        field_ops::add_assign(&mut num, &cb_tmp);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &d_val);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialWithCachedDenominators => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let mut b_cd = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let mut d_cd = evals.get_unchecked(idx[3])[j];
                        field_ops::add_assign(&mut b_cd, &lookup_additive_challenge);
                        field_ops::add_assign(&mut d_cd, &lookup_additive_challenge);
                        let mut ad_cd = a_val;
                        field_ops::mul_assign(&mut ad_cd, &d_cd);
                        let mut cb_cd = c_val;
                        field_ops::mul_assign(&mut cb_cd, &b_cd);
                        field_ops::sub_assign(&mut ad_cd, &cb_cd);
                        let mut den = b_cd;
                        field_ops::mul_assign(&mut den, &d_cd);
                        let out0 = ad_cd;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
            }
        }
    }
    acc
}
#[inline(always)]
unsafe fn layer_1_compute_claim(
    output_claims: &[BabyBearExt6; 273usize],
    batch_base: BabyBearExt6,
) -> BabyBearExt6 {
    const DESCS: [(usize, usize, usize); 146usize] = [
        (1usize, 0usize, 0usize),
        (1usize, 1usize, 0usize),
        (1usize, 2usize, 0usize),
        (1usize, 3usize, 0usize),
        (1usize, 4usize, 0usize),
        (1usize, 5usize, 0usize),
        (1usize, 6usize, 0usize),
        (1usize, 7usize, 0usize),
        (1usize, 8usize, 0usize),
        (1usize, 9usize, 0usize),
        (1usize, 10usize, 0usize),
        (1usize, 11usize, 0usize),
        (1usize, 12usize, 0usize),
        (1usize, 13usize, 0usize),
        (1usize, 14usize, 0usize),
        (2usize, 15usize, 16usize),
        (2usize, 17usize, 18usize),
        (2usize, 19usize, 20usize),
        (2usize, 21usize, 22usize),
        (2usize, 23usize, 24usize),
        (2usize, 25usize, 26usize),
        (2usize, 27usize, 28usize),
        (2usize, 29usize, 30usize),
        (2usize, 31usize, 32usize),
        (2usize, 33usize, 34usize),
        (2usize, 35usize, 36usize),
        (2usize, 37usize, 38usize),
        (2usize, 39usize, 40usize),
        (2usize, 41usize, 42usize),
        (2usize, 43usize, 44usize),
        (2usize, 45usize, 46usize),
        (2usize, 47usize, 48usize),
        (2usize, 49usize, 50usize),
        (2usize, 51usize, 52usize),
        (2usize, 53usize, 54usize),
        (2usize, 55usize, 56usize),
        (2usize, 57usize, 58usize),
        (2usize, 59usize, 60usize),
        (1usize, 61usize, 0usize),
        (1usize, 62usize, 0usize),
        (2usize, 63usize, 64usize),
        (2usize, 65usize, 66usize),
        (2usize, 67usize, 68usize),
        (2usize, 69usize, 70usize),
        (2usize, 71usize, 72usize),
        (2usize, 73usize, 74usize),
        (2usize, 75usize, 76usize),
        (2usize, 77usize, 78usize),
        (2usize, 79usize, 80usize),
        (2usize, 81usize, 82usize),
        (2usize, 83usize, 84usize),
        (2usize, 85usize, 86usize),
        (2usize, 87usize, 88usize),
        (2usize, 89usize, 90usize),
        (2usize, 91usize, 92usize),
        (2usize, 93usize, 94usize),
        (2usize, 95usize, 96usize),
        (2usize, 97usize, 98usize),
        (2usize, 99usize, 100usize),
        (2usize, 101usize, 102usize),
        (2usize, 103usize, 104usize),
        (2usize, 105usize, 106usize),
        (2usize, 107usize, 108usize),
        (2usize, 109usize, 110usize),
        (2usize, 111usize, 112usize),
        (2usize, 113usize, 114usize),
        (2usize, 115usize, 116usize),
        (2usize, 117usize, 118usize),
        (2usize, 119usize, 120usize),
        (2usize, 121usize, 122usize),
        (2usize, 123usize, 124usize),
        (2usize, 125usize, 126usize),
        (2usize, 127usize, 128usize),
        (2usize, 129usize, 130usize),
        (2usize, 131usize, 132usize),
        (2usize, 133usize, 134usize),
        (2usize, 135usize, 136usize),
        (2usize, 137usize, 138usize),
        (2usize, 139usize, 140usize),
        (2usize, 141usize, 142usize),
        (2usize, 143usize, 144usize),
        (2usize, 145usize, 146usize),
        (2usize, 147usize, 148usize),
        (2usize, 149usize, 150usize),
        (2usize, 151usize, 152usize),
        (2usize, 153usize, 154usize),
        (2usize, 155usize, 156usize),
        (2usize, 157usize, 158usize),
        (2usize, 159usize, 160usize),
        (2usize, 161usize, 162usize),
        (2usize, 163usize, 164usize),
        (2usize, 165usize, 166usize),
        (2usize, 167usize, 168usize),
        (2usize, 169usize, 170usize),
        (2usize, 171usize, 172usize),
        (2usize, 173usize, 174usize),
        (2usize, 175usize, 176usize),
        (2usize, 177usize, 178usize),
        (2usize, 179usize, 180usize),
        (2usize, 181usize, 182usize),
        (2usize, 183usize, 184usize),
        (2usize, 185usize, 186usize),
        (2usize, 187usize, 188usize),
        (2usize, 189usize, 190usize),
        (2usize, 191usize, 192usize),
        (2usize, 193usize, 194usize),
        (2usize, 195usize, 196usize),
        (2usize, 197usize, 198usize),
        (2usize, 199usize, 200usize),
        (2usize, 201usize, 202usize),
        (2usize, 203usize, 204usize),
        (2usize, 205usize, 206usize),
        (2usize, 207usize, 208usize),
        (2usize, 209usize, 210usize),
        (2usize, 211usize, 212usize),
        (2usize, 213usize, 214usize),
        (2usize, 215usize, 216usize),
        (2usize, 217usize, 218usize),
        (2usize, 219usize, 220usize),
        (2usize, 221usize, 222usize),
        (2usize, 223usize, 224usize),
        (2usize, 225usize, 226usize),
        (2usize, 227usize, 228usize),
        (2usize, 229usize, 230usize),
        (2usize, 231usize, 232usize),
        (2usize, 233usize, 234usize),
        (2usize, 235usize, 236usize),
        (2usize, 237usize, 238usize),
        (2usize, 239usize, 240usize),
        (2usize, 241usize, 242usize),
        (2usize, 243usize, 244usize),
        (2usize, 245usize, 246usize),
        (2usize, 247usize, 248usize),
        (2usize, 249usize, 250usize),
        (2usize, 251usize, 252usize),
        (2usize, 253usize, 254usize),
        (2usize, 255usize, 256usize),
        (2usize, 257usize, 258usize),
        (2usize, 259usize, 260usize),
        (2usize, 261usize, 262usize),
        (2usize, 263usize, 264usize),
        (2usize, 265usize, 266usize),
        (2usize, 267usize, 268usize),
        (2usize, 269usize, 270usize),
        (1usize, 271usize, 0usize),
        (1usize, 272usize, 0usize),
    ];
    super::common::compute_claim(output_claims, &DESCS, batch_base)
}
#[inline(always)]
#[allow(unused_mut)]
#[allow(clippy::too_many_arguments, clippy::needless_range_loop)]
unsafe fn layer_1_final_step_accumulator(
    evals: &[[BabyBearExt6; 1]],
    batch_base: BabyBearExt6,
    lookup_additive_challenge: BabyBearExt6,
    _lookup_alpha: BabyBearExt6,
    _linearization_challenges: &[BabyBearExt6],
    _permutation_argument_additive_part: BabyBearExt6,
    _address_high_bits_shift: u32,
    _inits_and_teardowns_top_bits: &[u32],
) -> [BabyBearExt6; 2] {
    let mut acc = [BabyBearExt6::ZERO; 2];
    {
        const SIMPLE_GATES: [(SimpleGateType, [usize; 4]); 146usize] = [
            (SimpleGateType::Copy, [0usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Product, [1usize, 3usize, 0usize, 0usize]),
            (SimpleGateType::Product, [5usize, 7usize, 0usize, 0usize]),
            (SimpleGateType::Product, [9usize, 11usize, 0usize, 0usize]),
            (SimpleGateType::Product, [13usize, 15usize, 0usize, 0usize]),
            (SimpleGateType::Product, [17usize, 19usize, 0usize, 0usize]),
            (SimpleGateType::Product, [21usize, 23usize, 0usize, 0usize]),
            (SimpleGateType::Product, [25usize, 27usize, 0usize, 0usize]),
            (SimpleGateType::Product, [2usize, 4usize, 0usize, 0usize]),
            (SimpleGateType::Product, [6usize, 8usize, 0usize, 0usize]),
            (SimpleGateType::Product, [10usize, 12usize, 0usize, 0usize]),
            (SimpleGateType::Product, [14usize, 16usize, 0usize, 0usize]),
            (SimpleGateType::Product, [18usize, 20usize, 0usize, 0usize]),
            (SimpleGateType::Product, [22usize, 24usize, 0usize, 0usize]),
            (SimpleGateType::Product, [26usize, 28usize, 0usize, 0usize]),
            (
                SimpleGateType::LookupUnbalanced,
                [61usize, 62usize, 63usize, 0usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [59usize, 60usize, 57usize, 58usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [55usize, 56usize, 53usize, 54usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [51usize, 52usize, 49usize, 50usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [47usize, 48usize, 45usize, 46usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [43usize, 44usize, 41usize, 42usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [39usize, 40usize, 37usize, 38usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [35usize, 36usize, 33usize, 34usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [31usize, 32usize, 29usize, 30usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [120usize, 121usize, 118usize, 119usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [116usize, 117usize, 114usize, 115usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [112usize, 113usize, 110usize, 111usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [108usize, 109usize, 106usize, 107usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [104usize, 105usize, 102usize, 103usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [100usize, 101usize, 98usize, 99usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [96usize, 97usize, 94usize, 95usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [92usize, 93usize, 90usize, 91usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [88usize, 89usize, 86usize, 87usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [84usize, 85usize, 82usize, 83usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [80usize, 81usize, 78usize, 79usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [76usize, 77usize, 74usize, 75usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [72usize, 73usize, 70usize, 71usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [68usize, 69usize, 66usize, 67usize],
            ),
            (SimpleGateType::Copy, [64usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [65usize, 0usize, 0usize, 0usize]),
            (
                SimpleGateType::LookupUnbalanced,
                [536usize, 537usize, 538usize, 0usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [534usize, 535usize, 532usize, 533usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [530usize, 531usize, 528usize, 529usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [526usize, 527usize, 524usize, 525usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [522usize, 523usize, 520usize, 521usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [518usize, 519usize, 516usize, 517usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [514usize, 515usize, 512usize, 513usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [510usize, 511usize, 508usize, 509usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [506usize, 507usize, 504usize, 505usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [502usize, 503usize, 500usize, 501usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [498usize, 499usize, 496usize, 497usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [494usize, 495usize, 492usize, 493usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [490usize, 491usize, 488usize, 489usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [486usize, 487usize, 484usize, 485usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [482usize, 483usize, 480usize, 481usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [478usize, 479usize, 476usize, 477usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [474usize, 475usize, 472usize, 473usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [470usize, 471usize, 468usize, 469usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [466usize, 467usize, 464usize, 465usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [462usize, 463usize, 460usize, 461usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [458usize, 459usize, 456usize, 457usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [454usize, 455usize, 452usize, 453usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [450usize, 451usize, 448usize, 449usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [446usize, 447usize, 444usize, 445usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [442usize, 443usize, 440usize, 441usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [438usize, 439usize, 436usize, 437usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [434usize, 435usize, 432usize, 433usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [430usize, 431usize, 428usize, 429usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [426usize, 427usize, 424usize, 425usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [422usize, 423usize, 420usize, 421usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [418usize, 419usize, 416usize, 417usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [414usize, 415usize, 412usize, 413usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [410usize, 411usize, 408usize, 409usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [406usize, 407usize, 404usize, 405usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [402usize, 403usize, 400usize, 401usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [398usize, 399usize, 396usize, 397usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [394usize, 395usize, 392usize, 393usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [390usize, 391usize, 388usize, 389usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [386usize, 387usize, 384usize, 385usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [382usize, 383usize, 380usize, 381usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [378usize, 379usize, 376usize, 377usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [374usize, 375usize, 372usize, 373usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [370usize, 371usize, 368usize, 369usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [366usize, 367usize, 364usize, 365usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [362usize, 363usize, 360usize, 361usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [358usize, 359usize, 356usize, 357usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [354usize, 355usize, 352usize, 353usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [350usize, 351usize, 348usize, 349usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [346usize, 347usize, 344usize, 345usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [342usize, 343usize, 340usize, 341usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [338usize, 339usize, 336usize, 337usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [334usize, 335usize, 332usize, 333usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [330usize, 331usize, 328usize, 329usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [326usize, 327usize, 324usize, 325usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [322usize, 323usize, 320usize, 321usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [318usize, 319usize, 316usize, 317usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [314usize, 315usize, 312usize, 313usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [310usize, 311usize, 308usize, 309usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [306usize, 307usize, 304usize, 305usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [302usize, 303usize, 300usize, 301usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [298usize, 299usize, 296usize, 297usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [294usize, 295usize, 292usize, 293usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [290usize, 291usize, 288usize, 289usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [286usize, 287usize, 284usize, 285usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [282usize, 283usize, 280usize, 281usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [278usize, 279usize, 276usize, 277usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [274usize, 275usize, 272usize, 273usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [270usize, 271usize, 268usize, 269usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [266usize, 267usize, 264usize, 265usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [262usize, 263usize, 260usize, 261usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [258usize, 259usize, 256usize, 257usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [254usize, 255usize, 252usize, 253usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [250usize, 251usize, 248usize, 249usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [246usize, 247usize, 244usize, 245usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [242usize, 243usize, 240usize, 241usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [238usize, 239usize, 236usize, 237usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [234usize, 235usize, 232usize, 233usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [230usize, 231usize, 228usize, 229usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [226usize, 227usize, 224usize, 225usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [222usize, 223usize, 220usize, 221usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [218usize, 219usize, 216usize, 217usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [214usize, 215usize, 212usize, 213usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [210usize, 211usize, 208usize, 209usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [206usize, 207usize, 204usize, 205usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [202usize, 203usize, 200usize, 201usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [198usize, 199usize, 196usize, 197usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [194usize, 195usize, 192usize, 193usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [190usize, 191usize, 188usize, 189usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [186usize, 187usize, 184usize, 185usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [182usize, 183usize, 180usize, 181usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [178usize, 179usize, 176usize, 177usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [174usize, 175usize, 172usize, 173usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [170usize, 171usize, 168usize, 169usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [166usize, 167usize, 164usize, 165usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [162usize, 163usize, 160usize, 161usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [158usize, 159usize, 156usize, 157usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [154usize, 155usize, 152usize, 153usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [150usize, 151usize, 148usize, 149usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [146usize, 147usize, 144usize, 145usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [142usize, 143usize, 140usize, 141usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [138usize, 139usize, 136usize, 137usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [134usize, 135usize, 132usize, 133usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [130usize, 131usize, 128usize, 129usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [126usize, 127usize, 124usize, 125usize],
            ),
            (SimpleGateType::Copy, [122usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [123usize, 0usize, 0usize, 0usize]),
        ];
        let mut _sg = 146usize;
        while _sg > 0 {
            _sg -= 1;
            let (gt, idx) = unsafe { *SIMPLE_GATES.get_unchecked(_sg) };
            match gt {
                SimpleGateType::Copy => {
                    for j in 0..1 {
                        let val = evals.get_unchecked(idx[0])[j];
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::Product => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vb = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vb);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::MaskToIdentity => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let mask_val = evals.get_unchecked(idx[1])[j];
                        field_ops::sub_assign_base(&mut val, &BabyBearField::ONE);
                        field_ops::mul_assign(&mut val, &mask_val);
                        field_ops::add_assign_base(&mut val, &BabyBearField::ONE);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::UnbalancedProduct => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vi = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vi);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialPair => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        let mut num = bg;
                        field_ops::add_assign(&mut num, &dg);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupWithSetup => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[2])[j];
                        let mut cb = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        field_ops::mul_assign(&mut cb, &bg);
                        let mut num = dg;
                        field_ops::sub_assign(&mut num, &cb);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupUnbalanced => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let mut r_g = evals.get_unchecked(idx[2])[j];
                        field_ops::add_assign(&mut r_g, &lookup_additive_challenge);
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &r_g);
                        field_ops::add_assign(&mut num, &b_val);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &r_g);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupAggregatePair => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let d_val = evals.get_unchecked(idx[3])[j];
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &d_val);
                        let mut cb_tmp = c_val;
                        field_ops::mul_assign(&mut cb_tmp, &b_val);
                        field_ops::add_assign(&mut num, &cb_tmp);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &d_val);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialWithCachedDenominators => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let mut b_cd = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let mut d_cd = evals.get_unchecked(idx[3])[j];
                        field_ops::add_assign(&mut b_cd, &lookup_additive_challenge);
                        field_ops::add_assign(&mut d_cd, &lookup_additive_challenge);
                        let mut ad_cd = a_val;
                        field_ops::mul_assign(&mut ad_cd, &d_cd);
                        let mut cb_cd = c_val;
                        field_ops::mul_assign(&mut cb_cd, &b_cd);
                        field_ops::sub_assign(&mut ad_cd, &cb_cd);
                        let mut den = b_cd;
                        field_ops::mul_assign(&mut den, &d_cd);
                        let out0 = ad_cd;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
            }
        }
    }
    acc
}
#[inline(always)]
unsafe fn layer_2_compute_claim(
    output_claims: &[BabyBearExt6; 141usize],
    batch_base: BabyBearExt6,
) -> BabyBearExt6 {
    const DESCS: [(usize, usize, usize); 78usize] = [
        (1usize, 0usize, 0usize),
        (1usize, 1usize, 0usize),
        (1usize, 2usize, 0usize),
        (1usize, 3usize, 0usize),
        (1usize, 4usize, 0usize),
        (1usize, 5usize, 0usize),
        (1usize, 6usize, 0usize),
        (1usize, 7usize, 0usize),
        (1usize, 8usize, 0usize),
        (2usize, 9usize, 10usize),
        (2usize, 11usize, 12usize),
        (2usize, 13usize, 14usize),
        (2usize, 15usize, 16usize),
        (1usize, 17usize, 0usize),
        (1usize, 18usize, 0usize),
        (2usize, 19usize, 20usize),
        (2usize, 21usize, 22usize),
        (2usize, 23usize, 24usize),
        (2usize, 25usize, 26usize),
        (2usize, 27usize, 28usize),
        (2usize, 29usize, 30usize),
        (2usize, 31usize, 32usize),
        (1usize, 33usize, 0usize),
        (1usize, 34usize, 0usize),
        (2usize, 35usize, 36usize),
        (2usize, 37usize, 38usize),
        (2usize, 39usize, 40usize),
        (2usize, 41usize, 42usize),
        (2usize, 43usize, 44usize),
        (2usize, 45usize, 46usize),
        (2usize, 47usize, 48usize),
        (2usize, 49usize, 50usize),
        (2usize, 51usize, 52usize),
        (2usize, 53usize, 54usize),
        (2usize, 55usize, 56usize),
        (2usize, 57usize, 58usize),
        (2usize, 59usize, 60usize),
        (2usize, 61usize, 62usize),
        (2usize, 63usize, 64usize),
        (2usize, 65usize, 66usize),
        (2usize, 67usize, 68usize),
        (2usize, 69usize, 70usize),
        (2usize, 71usize, 72usize),
        (2usize, 73usize, 74usize),
        (2usize, 75usize, 76usize),
        (2usize, 77usize, 78usize),
        (2usize, 79usize, 80usize),
        (2usize, 81usize, 82usize),
        (2usize, 83usize, 84usize),
        (2usize, 85usize, 86usize),
        (2usize, 87usize, 88usize),
        (2usize, 89usize, 90usize),
        (2usize, 91usize, 92usize),
        (2usize, 93usize, 94usize),
        (2usize, 95usize, 96usize),
        (2usize, 97usize, 98usize),
        (2usize, 99usize, 100usize),
        (2usize, 101usize, 102usize),
        (2usize, 103usize, 104usize),
        (2usize, 105usize, 106usize),
        (2usize, 107usize, 108usize),
        (2usize, 109usize, 110usize),
        (2usize, 111usize, 112usize),
        (2usize, 113usize, 114usize),
        (2usize, 115usize, 116usize),
        (2usize, 117usize, 118usize),
        (2usize, 119usize, 120usize),
        (2usize, 121usize, 122usize),
        (2usize, 123usize, 124usize),
        (2usize, 125usize, 126usize),
        (2usize, 127usize, 128usize),
        (2usize, 129usize, 130usize),
        (2usize, 131usize, 132usize),
        (2usize, 133usize, 134usize),
        (2usize, 135usize, 136usize),
        (2usize, 137usize, 138usize),
        (1usize, 139usize, 0usize),
        (1usize, 140usize, 0usize),
    ];
    super::common::compute_claim(output_claims, &DESCS, batch_base)
}
#[inline(always)]
#[allow(unused_mut)]
#[allow(clippy::too_many_arguments, clippy::needless_range_loop)]
unsafe fn layer_2_final_step_accumulator(
    evals: &[[BabyBearExt6; 1]],
    batch_base: BabyBearExt6,
    lookup_additive_challenge: BabyBearExt6,
    _lookup_alpha: BabyBearExt6,
    _linearization_challenges: &[BabyBearExt6],
    _permutation_argument_additive_part: BabyBearExt6,
    _address_high_bits_shift: u32,
    _inits_and_teardowns_top_bits: &[u32],
) -> [BabyBearExt6; 2] {
    let mut acc = [BabyBearExt6::ZERO; 2];
    {
        const SIMPLE_GATES: [(SimpleGateType, [usize; 4]); 78usize] = [
            (SimpleGateType::Copy, [0usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Product, [1usize, 2usize, 0usize, 0usize]),
            (SimpleGateType::Product, [3usize, 4usize, 0usize, 0usize]),
            (SimpleGateType::Product, [5usize, 6usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [7usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Product, [8usize, 9usize, 0usize, 0usize]),
            (SimpleGateType::Product, [10usize, 11usize, 0usize, 0usize]),
            (SimpleGateType::Product, [12usize, 13usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [14usize, 0usize, 0usize, 0usize]),
            (
                SimpleGateType::LookupAggregatePair,
                [31usize, 32usize, 29usize, 30usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [27usize, 28usize, 25usize, 26usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [23usize, 24usize, 21usize, 22usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [19usize, 20usize, 17usize, 18usize],
            ),
            (SimpleGateType::Copy, [15usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [16usize, 0usize, 0usize, 0usize]),
            (
                SimpleGateType::LookupAggregatePair,
                [61usize, 62usize, 59usize, 60usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [57usize, 58usize, 55usize, 56usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [53usize, 54usize, 51usize, 52usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [49usize, 50usize, 47usize, 48usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [45usize, 46usize, 43usize, 44usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [41usize, 42usize, 39usize, 40usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [37usize, 38usize, 35usize, 36usize],
            ),
            (SimpleGateType::Copy, [33usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [34usize, 0usize, 0usize, 0usize]),
            (
                SimpleGateType::LookupAggregatePair,
                [271usize, 272usize, 269usize, 270usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [267usize, 268usize, 265usize, 266usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [263usize, 264usize, 261usize, 262usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [259usize, 260usize, 257usize, 258usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [255usize, 256usize, 253usize, 254usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [251usize, 252usize, 249usize, 250usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [247usize, 248usize, 245usize, 246usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [243usize, 244usize, 241usize, 242usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [239usize, 240usize, 237usize, 238usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [235usize, 236usize, 233usize, 234usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [231usize, 232usize, 229usize, 230usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [227usize, 228usize, 225usize, 226usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [223usize, 224usize, 221usize, 222usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [219usize, 220usize, 217usize, 218usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [215usize, 216usize, 213usize, 214usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [211usize, 212usize, 209usize, 210usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [207usize, 208usize, 205usize, 206usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [203usize, 204usize, 201usize, 202usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [199usize, 200usize, 197usize, 198usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [195usize, 196usize, 193usize, 194usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [191usize, 192usize, 189usize, 190usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [187usize, 188usize, 185usize, 186usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [183usize, 184usize, 181usize, 182usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [179usize, 180usize, 177usize, 178usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [175usize, 176usize, 173usize, 174usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [171usize, 172usize, 169usize, 170usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [167usize, 168usize, 165usize, 166usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [163usize, 164usize, 161usize, 162usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [159usize, 160usize, 157usize, 158usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [155usize, 156usize, 153usize, 154usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [151usize, 152usize, 149usize, 150usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [147usize, 148usize, 145usize, 146usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [143usize, 144usize, 141usize, 142usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [139usize, 140usize, 137usize, 138usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [135usize, 136usize, 133usize, 134usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [131usize, 132usize, 129usize, 130usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [127usize, 128usize, 125usize, 126usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [123usize, 124usize, 121usize, 122usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [119usize, 120usize, 117usize, 118usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [115usize, 116usize, 113usize, 114usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [111usize, 112usize, 109usize, 110usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [107usize, 108usize, 105usize, 106usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [103usize, 104usize, 101usize, 102usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [99usize, 100usize, 97usize, 98usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [95usize, 96usize, 93usize, 94usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [91usize, 92usize, 89usize, 90usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [87usize, 88usize, 85usize, 86usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [83usize, 84usize, 81usize, 82usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [79usize, 80usize, 77usize, 78usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [75usize, 76usize, 73usize, 74usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [71usize, 72usize, 69usize, 70usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [67usize, 68usize, 65usize, 66usize],
            ),
            (SimpleGateType::Copy, [63usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [64usize, 0usize, 0usize, 0usize]),
        ];
        let mut _sg = 78usize;
        while _sg > 0 {
            _sg -= 1;
            let (gt, idx) = unsafe { *SIMPLE_GATES.get_unchecked(_sg) };
            match gt {
                SimpleGateType::Copy => {
                    for j in 0..1 {
                        let val = evals.get_unchecked(idx[0])[j];
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::Product => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vb = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vb);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::MaskToIdentity => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let mask_val = evals.get_unchecked(idx[1])[j];
                        field_ops::sub_assign_base(&mut val, &BabyBearField::ONE);
                        field_ops::mul_assign(&mut val, &mask_val);
                        field_ops::add_assign_base(&mut val, &BabyBearField::ONE);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::UnbalancedProduct => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vi = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vi);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialPair => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        let mut num = bg;
                        field_ops::add_assign(&mut num, &dg);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupWithSetup => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[2])[j];
                        let mut cb = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        field_ops::mul_assign(&mut cb, &bg);
                        let mut num = dg;
                        field_ops::sub_assign(&mut num, &cb);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupUnbalanced => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let mut r_g = evals.get_unchecked(idx[2])[j];
                        field_ops::add_assign(&mut r_g, &lookup_additive_challenge);
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &r_g);
                        field_ops::add_assign(&mut num, &b_val);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &r_g);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupAggregatePair => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let d_val = evals.get_unchecked(idx[3])[j];
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &d_val);
                        let mut cb_tmp = c_val;
                        field_ops::mul_assign(&mut cb_tmp, &b_val);
                        field_ops::add_assign(&mut num, &cb_tmp);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &d_val);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialWithCachedDenominators => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let mut b_cd = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let mut d_cd = evals.get_unchecked(idx[3])[j];
                        field_ops::add_assign(&mut b_cd, &lookup_additive_challenge);
                        field_ops::add_assign(&mut d_cd, &lookup_additive_challenge);
                        let mut ad_cd = a_val;
                        field_ops::mul_assign(&mut ad_cd, &d_cd);
                        let mut cb_cd = c_val;
                        field_ops::mul_assign(&mut cb_cd, &b_cd);
                        field_ops::sub_assign(&mut ad_cd, &cb_cd);
                        let mut den = b_cd;
                        field_ops::mul_assign(&mut den, &d_cd);
                        let out0 = ad_cd;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
            }
        }
    }
    acc
}
#[inline(always)]
unsafe fn layer_3_compute_claim(
    output_claims: &[BabyBearExt6; 73usize],
    batch_base: BabyBearExt6,
) -> BabyBearExt6 {
    const DESCS: [(usize, usize, usize); 41usize] = [
        (1usize, 0usize, 0usize),
        (1usize, 1usize, 0usize),
        (1usize, 2usize, 0usize),
        (1usize, 3usize, 0usize),
        (1usize, 4usize, 0usize),
        (2usize, 5usize, 6usize),
        (2usize, 7usize, 8usize),
        (1usize, 9usize, 0usize),
        (1usize, 10usize, 0usize),
        (2usize, 11usize, 12usize),
        (2usize, 13usize, 14usize),
        (2usize, 15usize, 16usize),
        (2usize, 17usize, 18usize),
        (2usize, 19usize, 20usize),
        (2usize, 21usize, 22usize),
        (2usize, 23usize, 24usize),
        (2usize, 25usize, 26usize),
        (2usize, 27usize, 28usize),
        (2usize, 29usize, 30usize),
        (2usize, 31usize, 32usize),
        (2usize, 33usize, 34usize),
        (2usize, 35usize, 36usize),
        (2usize, 37usize, 38usize),
        (2usize, 39usize, 40usize),
        (2usize, 41usize, 42usize),
        (2usize, 43usize, 44usize),
        (2usize, 45usize, 46usize),
        (2usize, 47usize, 48usize),
        (2usize, 49usize, 50usize),
        (2usize, 51usize, 52usize),
        (2usize, 53usize, 54usize),
        (2usize, 55usize, 56usize),
        (2usize, 57usize, 58usize),
        (2usize, 59usize, 60usize),
        (2usize, 61usize, 62usize),
        (2usize, 63usize, 64usize),
        (2usize, 65usize, 66usize),
        (2usize, 67usize, 68usize),
        (2usize, 69usize, 70usize),
        (1usize, 71usize, 0usize),
        (1usize, 72usize, 0usize),
    ];
    super::common::compute_claim(output_claims, &DESCS, batch_base)
}
#[inline(always)]
#[allow(unused_mut)]
#[allow(clippy::too_many_arguments, clippy::needless_range_loop)]
unsafe fn layer_3_final_step_accumulator(
    evals: &[[BabyBearExt6; 1]],
    batch_base: BabyBearExt6,
    lookup_additive_challenge: BabyBearExt6,
    _lookup_alpha: BabyBearExt6,
    _linearization_challenges: &[BabyBearExt6],
    _permutation_argument_additive_part: BabyBearExt6,
    _address_high_bits_shift: u32,
    _inits_and_teardowns_top_bits: &[u32],
) -> [BabyBearExt6; 2] {
    let mut acc = [BabyBearExt6::ZERO; 2];
    {
        const SIMPLE_GATES: [(SimpleGateType, [usize; 4]); 41usize] = [
            (SimpleGateType::Copy, [0usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Product, [1usize, 2usize, 0usize, 0usize]),
            (SimpleGateType::Product, [3usize, 4usize, 0usize, 0usize]),
            (SimpleGateType::Product, [5usize, 6usize, 0usize, 0usize]),
            (SimpleGateType::Product, [7usize, 8usize, 0usize, 0usize]),
            (
                SimpleGateType::LookupAggregatePair,
                [17usize, 18usize, 15usize, 16usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [13usize, 14usize, 11usize, 12usize],
            ),
            (SimpleGateType::Copy, [9usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [10usize, 0usize, 0usize, 0usize]),
            (
                SimpleGateType::LookupAggregatePair,
                [33usize, 34usize, 31usize, 32usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [29usize, 30usize, 27usize, 28usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [25usize, 26usize, 23usize, 24usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [21usize, 22usize, 19usize, 20usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [139usize, 140usize, 137usize, 138usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [135usize, 136usize, 133usize, 134usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [131usize, 132usize, 129usize, 130usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [127usize, 128usize, 125usize, 126usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [123usize, 124usize, 121usize, 122usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [119usize, 120usize, 117usize, 118usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [115usize, 116usize, 113usize, 114usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [111usize, 112usize, 109usize, 110usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [107usize, 108usize, 105usize, 106usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [103usize, 104usize, 101usize, 102usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [99usize, 100usize, 97usize, 98usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [95usize, 96usize, 93usize, 94usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [91usize, 92usize, 89usize, 90usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [87usize, 88usize, 85usize, 86usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [83usize, 84usize, 81usize, 82usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [79usize, 80usize, 77usize, 78usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [75usize, 76usize, 73usize, 74usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [71usize, 72usize, 69usize, 70usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [67usize, 68usize, 65usize, 66usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [63usize, 64usize, 61usize, 62usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [59usize, 60usize, 57usize, 58usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [55usize, 56usize, 53usize, 54usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [51usize, 52usize, 49usize, 50usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [47usize, 48usize, 45usize, 46usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [43usize, 44usize, 41usize, 42usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [39usize, 40usize, 37usize, 38usize],
            ),
            (SimpleGateType::Copy, [35usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [36usize, 0usize, 0usize, 0usize]),
        ];
        let mut _sg = 41usize;
        while _sg > 0 {
            _sg -= 1;
            let (gt, idx) = unsafe { *SIMPLE_GATES.get_unchecked(_sg) };
            match gt {
                SimpleGateType::Copy => {
                    for j in 0..1 {
                        let val = evals.get_unchecked(idx[0])[j];
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::Product => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vb = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vb);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::MaskToIdentity => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let mask_val = evals.get_unchecked(idx[1])[j];
                        field_ops::sub_assign_base(&mut val, &BabyBearField::ONE);
                        field_ops::mul_assign(&mut val, &mask_val);
                        field_ops::add_assign_base(&mut val, &BabyBearField::ONE);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::UnbalancedProduct => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vi = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vi);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialPair => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        let mut num = bg;
                        field_ops::add_assign(&mut num, &dg);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupWithSetup => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[2])[j];
                        let mut cb = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        field_ops::mul_assign(&mut cb, &bg);
                        let mut num = dg;
                        field_ops::sub_assign(&mut num, &cb);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupUnbalanced => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let mut r_g = evals.get_unchecked(idx[2])[j];
                        field_ops::add_assign(&mut r_g, &lookup_additive_challenge);
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &r_g);
                        field_ops::add_assign(&mut num, &b_val);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &r_g);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupAggregatePair => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let d_val = evals.get_unchecked(idx[3])[j];
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &d_val);
                        let mut cb_tmp = c_val;
                        field_ops::mul_assign(&mut cb_tmp, &b_val);
                        field_ops::add_assign(&mut num, &cb_tmp);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &d_val);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialWithCachedDenominators => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let mut b_cd = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let mut d_cd = evals.get_unchecked(idx[3])[j];
                        field_ops::add_assign(&mut b_cd, &lookup_additive_challenge);
                        field_ops::add_assign(&mut d_cd, &lookup_additive_challenge);
                        let mut ad_cd = a_val;
                        field_ops::mul_assign(&mut ad_cd, &d_cd);
                        let mut cb_cd = c_val;
                        field_ops::mul_assign(&mut cb_cd, &b_cd);
                        field_ops::sub_assign(&mut ad_cd, &cb_cd);
                        let mut den = b_cd;
                        field_ops::mul_assign(&mut den, &d_cd);
                        let out0 = ad_cd;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
            }
        }
    }
    acc
}
#[inline(always)]
unsafe fn layer_4_compute_claim(
    output_claims: &[BabyBearExt6; 39usize],
    batch_base: BabyBearExt6,
) -> BabyBearExt6 {
    const DESCS: [(usize, usize, usize); 23usize] = [
        (1usize, 0usize, 0usize),
        (1usize, 1usize, 0usize),
        (1usize, 2usize, 0usize),
        (2usize, 3usize, 4usize),
        (1usize, 5usize, 0usize),
        (1usize, 6usize, 0usize),
        (2usize, 7usize, 8usize),
        (2usize, 9usize, 10usize),
        (2usize, 11usize, 12usize),
        (2usize, 13usize, 14usize),
        (2usize, 15usize, 16usize),
        (2usize, 17usize, 18usize),
        (2usize, 19usize, 20usize),
        (2usize, 21usize, 22usize),
        (2usize, 23usize, 24usize),
        (2usize, 25usize, 26usize),
        (2usize, 27usize, 28usize),
        (2usize, 29usize, 30usize),
        (2usize, 31usize, 32usize),
        (2usize, 33usize, 34usize),
        (2usize, 35usize, 36usize),
        (1usize, 37usize, 0usize),
        (1usize, 38usize, 0usize),
    ];
    super::common::compute_claim(output_claims, &DESCS, batch_base)
}
#[inline(always)]
#[allow(unused_mut)]
#[allow(clippy::too_many_arguments, clippy::needless_range_loop)]
unsafe fn layer_4_final_step_accumulator(
    evals: &[[BabyBearExt6; 1]],
    batch_base: BabyBearExt6,
    lookup_additive_challenge: BabyBearExt6,
    _lookup_alpha: BabyBearExt6,
    _linearization_challenges: &[BabyBearExt6],
    _permutation_argument_additive_part: BabyBearExt6,
    _address_high_bits_shift: u32,
    _inits_and_teardowns_top_bits: &[u32],
) -> [BabyBearExt6; 2] {
    let mut acc = [BabyBearExt6::ZERO; 2];
    {
        const SIMPLE_GATES: [(SimpleGateType, [usize; 4]); 23usize] = [
            (SimpleGateType::Copy, [0usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Product, [1usize, 2usize, 0usize, 0usize]),
            (SimpleGateType::Product, [3usize, 4usize, 0usize, 0usize]),
            (
                SimpleGateType::LookupAggregatePair,
                [9usize, 10usize, 7usize, 8usize],
            ),
            (SimpleGateType::Copy, [5usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [6usize, 0usize, 0usize, 0usize]),
            (
                SimpleGateType::LookupAggregatePair,
                [17usize, 18usize, 15usize, 16usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [13usize, 14usize, 11usize, 12usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [71usize, 72usize, 69usize, 70usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [67usize, 68usize, 65usize, 66usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [63usize, 64usize, 61usize, 62usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [59usize, 60usize, 57usize, 58usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [55usize, 56usize, 53usize, 54usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [51usize, 52usize, 49usize, 50usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [47usize, 48usize, 45usize, 46usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [43usize, 44usize, 41usize, 42usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [39usize, 40usize, 37usize, 38usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [35usize, 36usize, 33usize, 34usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [31usize, 32usize, 29usize, 30usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [27usize, 28usize, 25usize, 26usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [23usize, 24usize, 21usize, 22usize],
            ),
            (SimpleGateType::Copy, [19usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [20usize, 0usize, 0usize, 0usize]),
        ];
        let mut _sg = 23usize;
        while _sg > 0 {
            _sg -= 1;
            let (gt, idx) = unsafe { *SIMPLE_GATES.get_unchecked(_sg) };
            match gt {
                SimpleGateType::Copy => {
                    for j in 0..1 {
                        let val = evals.get_unchecked(idx[0])[j];
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::Product => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vb = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vb);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::MaskToIdentity => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let mask_val = evals.get_unchecked(idx[1])[j];
                        field_ops::sub_assign_base(&mut val, &BabyBearField::ONE);
                        field_ops::mul_assign(&mut val, &mask_val);
                        field_ops::add_assign_base(&mut val, &BabyBearField::ONE);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::UnbalancedProduct => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vi = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vi);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialPair => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        let mut num = bg;
                        field_ops::add_assign(&mut num, &dg);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupWithSetup => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[2])[j];
                        let mut cb = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        field_ops::mul_assign(&mut cb, &bg);
                        let mut num = dg;
                        field_ops::sub_assign(&mut num, &cb);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupUnbalanced => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let mut r_g = evals.get_unchecked(idx[2])[j];
                        field_ops::add_assign(&mut r_g, &lookup_additive_challenge);
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &r_g);
                        field_ops::add_assign(&mut num, &b_val);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &r_g);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupAggregatePair => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let d_val = evals.get_unchecked(idx[3])[j];
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &d_val);
                        let mut cb_tmp = c_val;
                        field_ops::mul_assign(&mut cb_tmp, &b_val);
                        field_ops::add_assign(&mut num, &cb_tmp);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &d_val);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialWithCachedDenominators => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let mut b_cd = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let mut d_cd = evals.get_unchecked(idx[3])[j];
                        field_ops::add_assign(&mut b_cd, &lookup_additive_challenge);
                        field_ops::add_assign(&mut d_cd, &lookup_additive_challenge);
                        let mut ad_cd = a_val;
                        field_ops::mul_assign(&mut ad_cd, &d_cd);
                        let mut cb_cd = c_val;
                        field_ops::mul_assign(&mut cb_cd, &b_cd);
                        field_ops::sub_assign(&mut ad_cd, &cb_cd);
                        let mut den = b_cd;
                        field_ops::mul_assign(&mut den, &d_cd);
                        let out0 = ad_cd;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
            }
        }
    }
    acc
}
#[inline(always)]
unsafe fn layer_5_compute_claim(
    output_claims: &[BabyBearExt6; 20usize],
    batch_base: BabyBearExt6,
) -> BabyBearExt6 {
    const DESCS: [(usize, usize, usize); 11usize] = [
        (1usize, 0usize, 0usize),
        (1usize, 1usize, 0usize),
        (2usize, 2usize, 3usize),
        (2usize, 4usize, 5usize),
        (2usize, 6usize, 7usize),
        (2usize, 8usize, 9usize),
        (2usize, 10usize, 11usize),
        (2usize, 12usize, 13usize),
        (2usize, 14usize, 15usize),
        (2usize, 16usize, 17usize),
        (2usize, 18usize, 19usize),
    ];
    super::common::compute_claim(output_claims, &DESCS, batch_base)
}
#[inline(always)]
#[allow(unused_mut)]
#[allow(clippy::too_many_arguments, clippy::needless_range_loop)]
unsafe fn layer_5_final_step_accumulator(
    evals: &[[BabyBearExt6; 1]],
    batch_base: BabyBearExt6,
    lookup_additive_challenge: BabyBearExt6,
    _lookup_alpha: BabyBearExt6,
    _linearization_challenges: &[BabyBearExt6],
    _permutation_argument_additive_part: BabyBearExt6,
    _address_high_bits_shift: u32,
    _inits_and_teardowns_top_bits: &[u32],
) -> [BabyBearExt6; 2] {
    let mut acc = [BabyBearExt6::ZERO; 2];
    {
        const SIMPLE_GATES: [(SimpleGateType, [usize; 4]); 11usize] = [
            (
                SimpleGateType::MaskToIdentity,
                [1usize, 0usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::MaskToIdentity,
                [2usize, 0usize, 0usize, 0usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [5usize, 6usize, 3usize, 4usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [9usize, 10usize, 7usize, 8usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [37usize, 38usize, 35usize, 36usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [33usize, 34usize, 31usize, 32usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [29usize, 30usize, 27usize, 28usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [25usize, 26usize, 23usize, 24usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [21usize, 22usize, 19usize, 20usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [17usize, 18usize, 15usize, 16usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [13usize, 14usize, 11usize, 12usize],
            ),
        ];
        let mut _sg = 11usize;
        while _sg > 0 {
            _sg -= 1;
            let (gt, idx) = unsafe { *SIMPLE_GATES.get_unchecked(_sg) };
            match gt {
                SimpleGateType::Copy => {
                    for j in 0..1 {
                        let val = evals.get_unchecked(idx[0])[j];
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::Product => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vb = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vb);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::MaskToIdentity => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let mask_val = evals.get_unchecked(idx[1])[j];
                        field_ops::sub_assign_base(&mut val, &BabyBearField::ONE);
                        field_ops::mul_assign(&mut val, &mask_val);
                        field_ops::add_assign_base(&mut val, &BabyBearField::ONE);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::UnbalancedProduct => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vi = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vi);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialPair => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        let mut num = bg;
                        field_ops::add_assign(&mut num, &dg);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupWithSetup => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[2])[j];
                        let mut cb = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        field_ops::mul_assign(&mut cb, &bg);
                        let mut num = dg;
                        field_ops::sub_assign(&mut num, &cb);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupUnbalanced => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let mut r_g = evals.get_unchecked(idx[2])[j];
                        field_ops::add_assign(&mut r_g, &lookup_additive_challenge);
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &r_g);
                        field_ops::add_assign(&mut num, &b_val);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &r_g);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupAggregatePair => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let d_val = evals.get_unchecked(idx[3])[j];
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &d_val);
                        let mut cb_tmp = c_val;
                        field_ops::mul_assign(&mut cb_tmp, &b_val);
                        field_ops::add_assign(&mut num, &cb_tmp);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &d_val);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialWithCachedDenominators => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let mut b_cd = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let mut d_cd = evals.get_unchecked(idx[3])[j];
                        field_ops::add_assign(&mut b_cd, &lookup_additive_challenge);
                        field_ops::add_assign(&mut d_cd, &lookup_additive_challenge);
                        let mut ad_cd = a_val;
                        field_ops::mul_assign(&mut ad_cd, &d_cd);
                        let mut cb_cd = c_val;
                        field_ops::mul_assign(&mut cb_cd, &b_cd);
                        field_ops::sub_assign(&mut ad_cd, &cb_cd);
                        let mut den = b_cd;
                        field_ops::mul_assign(&mut den, &d_cd);
                        let out0 = ad_cd;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
            }
        }
    }
    acc
}
#[inline(always)]
unsafe fn layer_6_compute_claim(
    output_claims: &[BabyBearExt6; 14usize],
    batch_base: BabyBearExt6,
) -> BabyBearExt6 {
    const DESCS: [(usize, usize, usize); 11usize] = [
        (2usize, 0usize, 1usize),
        (2usize, 2usize, 3usize),
        (2usize, 4usize, 5usize),
        (1usize, 6usize, 0usize),
        (1usize, 7usize, 0usize),
        (1usize, 8usize, 0usize),
        (1usize, 9usize, 0usize),
        (1usize, 10usize, 0usize),
        (1usize, 11usize, 0usize),
        (1usize, 12usize, 0usize),
        (1usize, 13usize, 0usize),
    ];
    super::common::compute_claim(output_claims, &DESCS, batch_base)
}
#[inline(always)]
#[allow(unused_mut)]
#[allow(clippy::too_many_arguments, clippy::needless_range_loop)]
unsafe fn layer_6_final_step_accumulator(
    evals: &[[BabyBearExt6; 1]],
    batch_base: BabyBearExt6,
    lookup_additive_challenge: BabyBearExt6,
    _lookup_alpha: BabyBearExt6,
    _linearization_challenges: &[BabyBearExt6],
    _permutation_argument_additive_part: BabyBearExt6,
    _address_high_bits_shift: u32,
    _inits_and_teardowns_top_bits: &[u32],
) -> [BabyBearExt6; 2] {
    let mut acc = [BabyBearExt6::ZERO; 2];
    {
        const SIMPLE_GATES: [(SimpleGateType, [usize; 4]); 11usize] = [
            (
                SimpleGateType::LookupAggregatePair,
                [18usize, 19usize, 16usize, 17usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [14usize, 15usize, 12usize, 13usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [10usize, 11usize, 8usize, 9usize],
            ),
            (SimpleGateType::Copy, [6usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [7usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [0usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [1usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [2usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [3usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [4usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [5usize, 0usize, 0usize, 0usize]),
        ];
        let mut _sg = 11usize;
        while _sg > 0 {
            _sg -= 1;
            let (gt, idx) = unsafe { *SIMPLE_GATES.get_unchecked(_sg) };
            match gt {
                SimpleGateType::Copy => {
                    for j in 0..1 {
                        let val = evals.get_unchecked(idx[0])[j];
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::Product => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vb = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vb);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::MaskToIdentity => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let mask_val = evals.get_unchecked(idx[1])[j];
                        field_ops::sub_assign_base(&mut val, &BabyBearField::ONE);
                        field_ops::mul_assign(&mut val, &mask_val);
                        field_ops::add_assign_base(&mut val, &BabyBearField::ONE);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::UnbalancedProduct => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vi = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vi);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialPair => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        let mut num = bg;
                        field_ops::add_assign(&mut num, &dg);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupWithSetup => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[2])[j];
                        let mut cb = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        field_ops::mul_assign(&mut cb, &bg);
                        let mut num = dg;
                        field_ops::sub_assign(&mut num, &cb);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupUnbalanced => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let mut r_g = evals.get_unchecked(idx[2])[j];
                        field_ops::add_assign(&mut r_g, &lookup_additive_challenge);
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &r_g);
                        field_ops::add_assign(&mut num, &b_val);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &r_g);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupAggregatePair => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let d_val = evals.get_unchecked(idx[3])[j];
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &d_val);
                        let mut cb_tmp = c_val;
                        field_ops::mul_assign(&mut cb_tmp, &b_val);
                        field_ops::add_assign(&mut num, &cb_tmp);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &d_val);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialWithCachedDenominators => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let mut b_cd = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let mut d_cd = evals.get_unchecked(idx[3])[j];
                        field_ops::add_assign(&mut b_cd, &lookup_additive_challenge);
                        field_ops::add_assign(&mut d_cd, &lookup_additive_challenge);
                        let mut ad_cd = a_val;
                        field_ops::mul_assign(&mut ad_cd, &d_cd);
                        let mut cb_cd = c_val;
                        field_ops::mul_assign(&mut cb_cd, &b_cd);
                        field_ops::sub_assign(&mut ad_cd, &cb_cd);
                        let mut den = b_cd;
                        field_ops::mul_assign(&mut den, &d_cd);
                        let out0 = ad_cd;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
            }
        }
    }
    acc
}
#[inline(always)]
unsafe fn layer_7_compute_claim(
    output_claims: &[BabyBearExt6; 10usize],
    batch_base: BabyBearExt6,
) -> BabyBearExt6 {
    const DESCS: [(usize, usize, usize); 8usize] = [
        (2usize, 0usize, 1usize),
        (2usize, 2usize, 3usize),
        (1usize, 4usize, 0usize),
        (1usize, 5usize, 0usize),
        (1usize, 6usize, 0usize),
        (1usize, 7usize, 0usize),
        (1usize, 8usize, 0usize),
        (1usize, 9usize, 0usize),
    ];
    super::common::compute_claim(output_claims, &DESCS, batch_base)
}
#[inline(always)]
#[allow(unused_mut)]
#[allow(clippy::too_many_arguments, clippy::needless_range_loop)]
unsafe fn layer_7_final_step_accumulator(
    evals: &[[BabyBearExt6; 1]],
    batch_base: BabyBearExt6,
    lookup_additive_challenge: BabyBearExt6,
    _lookup_alpha: BabyBearExt6,
    _linearization_challenges: &[BabyBearExt6],
    _permutation_argument_additive_part: BabyBearExt6,
    _address_high_bits_shift: u32,
    _inits_and_teardowns_top_bits: &[u32],
) -> [BabyBearExt6; 2] {
    let mut acc = [BabyBearExt6::ZERO; 2];
    {
        const SIMPLE_GATES: [(SimpleGateType, [usize; 4]); 8usize] = [
            (
                SimpleGateType::LookupAggregatePair,
                [6usize, 7usize, 4usize, 5usize],
            ),
            (
                SimpleGateType::LookupAggregatePair,
                [2usize, 3usize, 0usize, 1usize],
            ),
            (SimpleGateType::Copy, [8usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [9usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [10usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [11usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [12usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [13usize, 0usize, 0usize, 0usize]),
        ];
        let mut _sg = 8usize;
        while _sg > 0 {
            _sg -= 1;
            let (gt, idx) = unsafe { *SIMPLE_GATES.get_unchecked(_sg) };
            match gt {
                SimpleGateType::Copy => {
                    for j in 0..1 {
                        let val = evals.get_unchecked(idx[0])[j];
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::Product => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vb = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vb);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::MaskToIdentity => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let mask_val = evals.get_unchecked(idx[1])[j];
                        field_ops::sub_assign_base(&mut val, &BabyBearField::ONE);
                        field_ops::mul_assign(&mut val, &mask_val);
                        field_ops::add_assign_base(&mut val, &BabyBearField::ONE);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::UnbalancedProduct => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vi = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vi);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialPair => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        let mut num = bg;
                        field_ops::add_assign(&mut num, &dg);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupWithSetup => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[2])[j];
                        let mut cb = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        field_ops::mul_assign(&mut cb, &bg);
                        let mut num = dg;
                        field_ops::sub_assign(&mut num, &cb);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupUnbalanced => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let mut r_g = evals.get_unchecked(idx[2])[j];
                        field_ops::add_assign(&mut r_g, &lookup_additive_challenge);
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &r_g);
                        field_ops::add_assign(&mut num, &b_val);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &r_g);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupAggregatePair => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let d_val = evals.get_unchecked(idx[3])[j];
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &d_val);
                        let mut cb_tmp = c_val;
                        field_ops::mul_assign(&mut cb_tmp, &b_val);
                        field_ops::add_assign(&mut num, &cb_tmp);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &d_val);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialWithCachedDenominators => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let mut b_cd = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let mut d_cd = evals.get_unchecked(idx[3])[j];
                        field_ops::add_assign(&mut b_cd, &lookup_additive_challenge);
                        field_ops::add_assign(&mut d_cd, &lookup_additive_challenge);
                        let mut ad_cd = a_val;
                        field_ops::mul_assign(&mut ad_cd, &d_cd);
                        let mut cb_cd = c_val;
                        field_ops::mul_assign(&mut cb_cd, &b_cd);
                        field_ops::sub_assign(&mut ad_cd, &cb_cd);
                        let mut den = b_cd;
                        field_ops::mul_assign(&mut den, &d_cd);
                        let out0 = ad_cd;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
            }
        }
    }
    acc
}
#[inline(always)]
unsafe fn layer_8_compute_claim(
    output_claims: &[BabyBearExt6; 8usize],
    batch_base: BabyBearExt6,
) -> BabyBearExt6 {
    const DESCS: [(usize, usize, usize); 7usize] = [
        (2usize, 0usize, 1usize),
        (1usize, 2usize, 0usize),
        (1usize, 3usize, 0usize),
        (1usize, 4usize, 0usize),
        (1usize, 5usize, 0usize),
        (1usize, 6usize, 0usize),
        (1usize, 7usize, 0usize),
    ];
    super::common::compute_claim(output_claims, &DESCS, batch_base)
}
#[inline(always)]
#[allow(unused_mut)]
#[allow(clippy::too_many_arguments, clippy::needless_range_loop)]
unsafe fn layer_8_final_step_accumulator(
    evals: &[[BabyBearExt6; 1]],
    batch_base: BabyBearExt6,
    lookup_additive_challenge: BabyBearExt6,
    _lookup_alpha: BabyBearExt6,
    _linearization_challenges: &[BabyBearExt6],
    _permutation_argument_additive_part: BabyBearExt6,
    _address_high_bits_shift: u32,
    _inits_and_teardowns_top_bits: &[u32],
) -> [BabyBearExt6; 2] {
    let mut acc = [BabyBearExt6::ZERO; 2];
    {
        const SIMPLE_GATES: [(SimpleGateType, [usize; 4]); 7usize] = [
            (
                SimpleGateType::LookupAggregatePair,
                [2usize, 3usize, 0usize, 1usize],
            ),
            (SimpleGateType::Copy, [4usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [5usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [6usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [7usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [8usize, 0usize, 0usize, 0usize]),
            (SimpleGateType::Copy, [9usize, 0usize, 0usize, 0usize]),
        ];
        let mut _sg = 7usize;
        while _sg > 0 {
            _sg -= 1;
            let (gt, idx) = unsafe { *SIMPLE_GATES.get_unchecked(_sg) };
            match gt {
                SimpleGateType::Copy => {
                    for j in 0..1 {
                        let val = evals.get_unchecked(idx[0])[j];
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::Product => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vb = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vb);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::MaskToIdentity => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let mask_val = evals.get_unchecked(idx[1])[j];
                        field_ops::sub_assign_base(&mut val, &BabyBearField::ONE);
                        field_ops::mul_assign(&mut val, &mask_val);
                        field_ops::add_assign_base(&mut val, &BabyBearField::ONE);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::UnbalancedProduct => {
                    for j in 0..1 {
                        let mut val = evals.get_unchecked(idx[0])[j];
                        let vi = evals.get_unchecked(idx[1])[j];
                        field_ops::mul_assign(&mut val, &vi);
                        {
                            let mut h = val;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialPair => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        let mut num = bg;
                        field_ops::add_assign(&mut num, &dg);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupWithSetup => {
                    for j in 0..1 {
                        let mut bg = evals.get_unchecked(idx[0])[j];
                        let mut dg = evals.get_unchecked(idx[2])[j];
                        let mut cb = evals.get_unchecked(idx[1])[j];
                        field_ops::add_assign(&mut bg, &lookup_additive_challenge);
                        field_ops::add_assign(&mut dg, &lookup_additive_challenge);
                        field_ops::mul_assign(&mut cb, &bg);
                        let mut num = dg;
                        field_ops::sub_assign(&mut num, &cb);
                        let mut den = bg;
                        field_ops::mul_assign(&mut den, &dg);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupUnbalanced => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let mut r_g = evals.get_unchecked(idx[2])[j];
                        field_ops::add_assign(&mut r_g, &lookup_additive_challenge);
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &r_g);
                        field_ops::add_assign(&mut num, &b_val);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &r_g);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupAggregatePair => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let b_val = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let d_val = evals.get_unchecked(idx[3])[j];
                        let mut num = a_val;
                        field_ops::mul_assign(&mut num, &d_val);
                        let mut cb_tmp = c_val;
                        field_ops::mul_assign(&mut cb_tmp, &b_val);
                        field_ops::add_assign(&mut num, &cb_tmp);
                        let mut den = b_val;
                        field_ops::mul_assign(&mut den, &d_val);
                        let out0 = num;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
                SimpleGateType::LookupInitialWithCachedDenominators => {
                    for j in 0..1 {
                        let a_val = evals.get_unchecked(idx[0])[j];
                        let mut b_cd = evals.get_unchecked(idx[1])[j];
                        let c_val = evals.get_unchecked(idx[2])[j];
                        let mut d_cd = evals.get_unchecked(idx[3])[j];
                        field_ops::add_assign(&mut b_cd, &lookup_additive_challenge);
                        field_ops::add_assign(&mut d_cd, &lookup_additive_challenge);
                        let mut ad_cd = a_val;
                        field_ops::mul_assign(&mut ad_cd, &d_cd);
                        let mut cb_cd = c_val;
                        field_ops::mul_assign(&mut cb_cd, &b_cd);
                        field_ops::sub_assign(&mut ad_cd, &cb_cd);
                        let mut den = b_cd;
                        field_ops::mul_assign(&mut den, &d_cd);
                        let out0 = ad_cd;
                        let out1 = den;
                        {
                            let mut h = out1;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                        {
                            let mut h = out0;
                            field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                            acc[j] = h;
                        }
                    }
                }
            }
        }
    }
    acc
}
#[inline(always)]
unsafe fn dim_reducing_compute_claim(
    output_claims: &[BabyBearExt6; 8usize],
    batch_base: BabyBearExt6,
) -> BabyBearExt6 {
    let mut combined = *output_claims.get_unchecked(7usize);
    {
        let mut h = *output_claims.get_unchecked(6usize);
        field_ops::add_assign_product(&mut h, &combined, &batch_base);
        combined = h;
    }
    {
        let mut h = *output_claims.get_unchecked(5usize);
        field_ops::add_assign_product(&mut h, &combined, &batch_base);
        combined = h;
    }
    {
        let mut h = *output_claims.get_unchecked(4usize);
        field_ops::add_assign_product(&mut h, &combined, &batch_base);
        combined = h;
    }
    {
        let mut h = *output_claims.get_unchecked(3usize);
        field_ops::add_assign_product(&mut h, &combined, &batch_base);
        combined = h;
    }
    {
        let mut h = *output_claims.get_unchecked(2usize);
        field_ops::add_assign_product(&mut h, &combined, &batch_base);
        combined = h;
    }
    {
        let mut h = *output_claims.get_unchecked(1usize);
        field_ops::add_assign_product(&mut h, &combined, &batch_base);
        combined = h;
    }
    {
        let mut h = *output_claims.get_unchecked(0usize);
        field_ops::add_assign_product(&mut h, &combined, &batch_base);
        combined = h;
    }
    combined
}
#[inline(always)]
unsafe fn dim_reducing_final_step_accumulator(
    evals: &[[BabyBearExt6; 2]],
    batch_base: BabyBearExt6,
    indices: &[usize],
) -> BabyBearExt6 {
    let mut acc: BabyBearExt6;
    {
        let si0 = unsafe { *indices.get_unchecked(6usize) };
        let si1 = unsafe { *indices.get_unchecked(7usize) };
        let v0 = unsafe { evals.get_unchecked(si0) };
        let v1 = unsafe { evals.get_unchecked(si1) };
        let v0a = unsafe { *v0.get_unchecked(0) };
        let v0b = unsafe { *v0.get_unchecked(1) };
        let v1a = unsafe { *v1.get_unchecked(0) };
        let v1b = unsafe { *v1.get_unchecked(1) };
        let mut num = v0a;
        field_ops::mul_assign(&mut num, &v1b);
        let mut cb_tmp = v0b;
        field_ops::mul_assign(&mut cb_tmp, &v1a);
        field_ops::add_assign(&mut num, &cb_tmp);
        let mut den = v1a;
        field_ops::mul_assign(&mut den, &v1b);
        acc = den;
        {
            let mut h = num;
            field_ops::add_assign_product(&mut h, &acc, &batch_base);
            acc = h;
        }
    }
    {
        let si0 = unsafe { *indices.get_unchecked(4usize) };
        let si1 = unsafe { *indices.get_unchecked(5usize) };
        let v0 = unsafe { evals.get_unchecked(si0) };
        let v1 = unsafe { evals.get_unchecked(si1) };
        let v0a = unsafe { *v0.get_unchecked(0) };
        let v0b = unsafe { *v0.get_unchecked(1) };
        let v1a = unsafe { *v1.get_unchecked(0) };
        let v1b = unsafe { *v1.get_unchecked(1) };
        let mut num = v0a;
        field_ops::mul_assign(&mut num, &v1b);
        let mut cb_tmp = v0b;
        field_ops::mul_assign(&mut cb_tmp, &v1a);
        field_ops::add_assign(&mut num, &cb_tmp);
        let mut den = v1a;
        field_ops::mul_assign(&mut den, &v1b);
        {
            let mut h = den;
            field_ops::add_assign_product(&mut h, &acc, &batch_base);
            acc = h;
        }
        {
            let mut h = num;
            field_ops::add_assign_product(&mut h, &acc, &batch_base);
            acc = h;
        }
    }
    {
        let si0 = unsafe { *indices.get_unchecked(2usize) };
        let si1 = unsafe { *indices.get_unchecked(3usize) };
        let v0 = unsafe { evals.get_unchecked(si0) };
        let v1 = unsafe { evals.get_unchecked(si1) };
        let v0a = unsafe { *v0.get_unchecked(0) };
        let v0b = unsafe { *v0.get_unchecked(1) };
        let v1a = unsafe { *v1.get_unchecked(0) };
        let v1b = unsafe { *v1.get_unchecked(1) };
        let mut num = v0a;
        field_ops::mul_assign(&mut num, &v1b);
        let mut cb_tmp = v0b;
        field_ops::mul_assign(&mut cb_tmp, &v1a);
        field_ops::add_assign(&mut num, &cb_tmp);
        let mut den = v1a;
        field_ops::mul_assign(&mut den, &v1b);
        {
            let mut h = den;
            field_ops::add_assign_product(&mut h, &acc, &batch_base);
            acc = h;
        }
        {
            let mut h = num;
            field_ops::add_assign_product(&mut h, &acc, &batch_base);
            acc = h;
        }
    }
    {
        let si = unsafe { *indices.get_unchecked(1usize) };
        let es = unsafe { evals.get_unchecked(si) };
        let e0 = unsafe { *es.get_unchecked(0) };
        let e1 = unsafe { *es.get_unchecked(1) };
        let mut v01 = e0;
        field_ops::mul_assign(&mut v01, &e1);
        {
            let mut h = v01;
            field_ops::add_assign_product(&mut h, &acc, &batch_base);
            acc = h;
        }
    }
    {
        let si = unsafe { *indices.get_unchecked(0usize) };
        let es = unsafe { evals.get_unchecked(si) };
        let e0 = unsafe { *es.get_unchecked(0) };
        let e1 = unsafe { *es.get_unchecked(1) };
        let mut v01 = e0;
        field_ops::mul_assign(&mut v01, &e1);
        {
            let mut h = v01;
            field_ops::add_assign_product(&mut h, &acc, &batch_base);
            acc = h;
        }
    }
    acc
}
#[doc = " Closed-form eval of VirtualSetup(RangeCheck16Bits) at `state.prev_point` (lower 16 bits free, top bits forced to zero)."]
#[doc = " Source: prover/src/gkr/virtual_polys/range_check.rs."]
#[doc = " The `prev_claims` index is the position assigned to this VirtualSetup poly by the"]
#[doc = " canonical layer-0 layout (memory cols → witness cols → setup cols → virtual setups → others)."]
#[inline(always)]
fn check_virtual_setup_range_check_16bits<E: ErrorCreator>(
    state: &LayerState<BabyBearExt6, CLAIM_POINT_CAPACITY, GKR_ADDRS>,
) -> Result<(), E::Error> {
    unsafe {
        let pt = state.prev_point.as_slice().get_unchecked(..20usize);
        let mut result: BabyBearExt6 = BabyBearExt6::ZERO;
        let mut prefactor: BabyBearField = BabyBearField::ONE;
        let mut k: usize = 0;
        while k < 16usize {
            let mut t = *pt.get_unchecked(k);
            field_ops::mul_assign_by_base(&mut t, &prefactor);
            field_ops::add_assign(&mut result, &t);
            field_ops::double(&mut prefactor);
            k += 1;
        }
        while k < 20usize {
            let mut t: BabyBearExt6 = BabyBearExt6::ONE;
            let p = pt.get_unchecked(k);
            field_ops::sub_assign(&mut t, p);
            field_ops::mul_assign(&mut result, &t);
            k += 1;
        }
        if result != *state.prev_claims.get_unchecked(814usize) {
            return Err(E::gkr_virtual_setup_eval_mismatch(814usize));
        }
    }
    Ok(())
}
#[doc = " Closed-form eval of VirtualSetup(RangeCheckTimestamp) at `state.prev_point` (lower 19 bits free, top bits forced to zero)."]
#[doc = " Source: prover/src/gkr/virtual_polys/range_check.rs."]
#[doc = " The `prev_claims` index is the position assigned to this VirtualSetup poly by the"]
#[doc = " canonical layer-0 layout (memory cols → witness cols → setup cols → virtual setups → others)."]
#[inline(always)]
fn check_virtual_setup_range_check_timestamp<E: ErrorCreator>(
    state: &LayerState<BabyBearExt6, CLAIM_POINT_CAPACITY, GKR_ADDRS>,
) -> Result<(), E::Error> {
    unsafe {
        let pt = state.prev_point.as_slice().get_unchecked(..20usize);
        let mut result: BabyBearExt6 = BabyBearExt6::ZERO;
        let mut prefactor: BabyBearField = BabyBearField::ONE;
        let mut k: usize = 0;
        while k < 19usize {
            let mut t = *pt.get_unchecked(k);
            field_ops::mul_assign_by_base(&mut t, &prefactor);
            field_ops::add_assign(&mut result, &t);
            field_ops::double(&mut prefactor);
            k += 1;
        }
        while k < 20usize {
            let mut t: BabyBearExt6 = BabyBearExt6::ONE;
            let p = pt.get_unchecked(k);
            field_ops::sub_assign(&mut t, p);
            field_ops::mul_assign(&mut result, &t);
            k += 1;
        }
        if result != *state.prev_claims.get_unchecked(815usize) {
            return Err(E::gkr_virtual_setup_eval_mismatch(815usize));
        }
    }
    Ok(())
}
#[allow(unused_unsafe)]
pub(crate) fn verify_gkr<I: NonDeterminismSource<BabyBearField>, E: ErrorCreator>(
    external_challenges: &GKRExternalChallenges<BabyBearField, BabyBearExt6>,
    initial_transcript: &ConcreteInitialTranscript,
    ts: &mut ::verifier_common::structs::TranscriptState,
    nd_source: &mut I,
    claim_point: &mut LazyVec<BabyBearExt6, CLAIM_POINT_CAPACITY>,
    base_layer_claims: &mut LazyVec<BabyBearExt6, GKR_ADDRS>,
) -> Result<ConcreteGKRVerifierOutput, E::Error> {
    unsafe {
        let mut init_challenges = [BabyBearExt6::ZERO; 2];
        read_and_verify_pow::<I>(ts, LOOKUP_CHALLENGES_POW_BITS, nd_source);
        draw_field_els_into_after_pow::<DRAW_BUF_CAPACITY>(ts, &mut init_challenges);
        let [lookup_alpha, lookup_additive_challenge] = init_challenges;
        let address_high_bits_shift: u32 = 0u32;
        let mut evals_commit_buf = CommitBuf::<GKR_EVALS_COMMIT_BUF>::new();
        let evals_data_words = 128usize * EXT_DEGREE;
        {
            let mut i = 0;
            while i < evals_data_words {
                evals_commit_buf
                    .data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                i += 1;
            }
        }
        ts.commit(&mut evals_commit_buf, evals_data_words);
        let evals_slice: &[BabyBearExt6] = unsafe { evals_commit_buf.data_as(128usize) };
        let mut all_challenges = LazyVec::<BabyBearExt6, { CLAIM_POINT_CAPACITY + 1 }>::new();
        draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(
            ts,
            &mut all_challenges.spare_capacity_mut()[..5usize],
        );
        unsafe {
            all_challenges.set_len(5usize);
        }
        let batching_challenge = *all_challenges.get(5usize - 1);
        let mut eq_buf = LazyVec::<BabyBearExt6, 16usize>::new();
        let eq_challenges: &[BabyBearExt6; 4usize] = all_challenges.as_slice()[..4usize]
            .try_into()
            .unwrap_unchecked();
        make_eq_poly(eq_challenges, &mut eq_buf);
        let prev_claims = base_layer_claims;
        prev_claims.clear();
        {
            let vals: &[BabyBearExt6; 16usize] =
                evals_slice[0usize..16usize].try_into().unwrap_unchecked();
            let eq_arr: &[BabyBearExt6; 16usize] = eq_buf.as_slice().try_into().unwrap_unchecked();
            let claim = dot_eq(vals, eq_arr);
            prev_claims.push(claim);
        }
        {
            let vals: &[BabyBearExt6; 16usize] =
                evals_slice[16usize..32usize].try_into().unwrap_unchecked();
            let eq_arr: &[BabyBearExt6; 16usize] = eq_buf.as_slice().try_into().unwrap_unchecked();
            let claim = dot_eq(vals, eq_arr);
            prev_claims.push(claim);
        }
        {
            let vals: &[BabyBearExt6; 16usize] =
                evals_slice[32usize..48usize].try_into().unwrap_unchecked();
            let eq_arr: &[BabyBearExt6; 16usize] = eq_buf.as_slice().try_into().unwrap_unchecked();
            let claim = dot_eq(vals, eq_arr);
            prev_claims.push(claim);
        }
        {
            let vals: &[BabyBearExt6; 16usize] =
                evals_slice[48usize..64usize].try_into().unwrap_unchecked();
            let eq_arr: &[BabyBearExt6; 16usize] = eq_buf.as_slice().try_into().unwrap_unchecked();
            let claim = dot_eq(vals, eq_arr);
            prev_claims.push(claim);
        }
        {
            let vals: &[BabyBearExt6; 16usize] =
                evals_slice[64usize..80usize].try_into().unwrap_unchecked();
            let eq_arr: &[BabyBearExt6; 16usize] = eq_buf.as_slice().try_into().unwrap_unchecked();
            let claim = dot_eq(vals, eq_arr);
            prev_claims.push(claim);
        }
        {
            let vals: &[BabyBearExt6; 16usize] =
                evals_slice[80usize..96usize].try_into().unwrap_unchecked();
            let eq_arr: &[BabyBearExt6; 16usize] = eq_buf.as_slice().try_into().unwrap_unchecked();
            let claim = dot_eq(vals, eq_arr);
            prev_claims.push(claim);
        }
        {
            let vals: &[BabyBearExt6; 16usize] =
                evals_slice[96usize..112usize].try_into().unwrap_unchecked();
            let eq_arr: &[BabyBearExt6; 16usize] = eq_buf.as_slice().try_into().unwrap_unchecked();
            let claim = dot_eq(vals, eq_arr);
            prev_claims.push(claim);
        }
        {
            let vals: &[BabyBearExt6; 16usize] = evals_slice[112usize..128usize]
                .try_into()
                .unwrap_unchecked();
            let eq_arr: &[BabyBearExt6; 16usize] = eq_buf.as_slice().try_into().unwrap_unchecked();
            let claim = dot_eq(vals, eq_arr);
            prev_claims.push(claim);
        }
        let prev_point = claim_point;
        prev_point.clear();
        for i in 0..4usize {
            prev_point.push(*all_challenges.get(i));
        }
        let mut state = LayerState {
            prev_point,
            prev_claims,
            batching_challenge,
        };
        let mut eval_buf = CommitBuf::<GKR_EVAL_BUF>::new();
        const DIM_REDUCE_INDICES_9: [usize; 8usize] = [
            2usize, 3usize, 4usize, 5usize, 6usize, 7usize, 0usize, 1usize,
        ];
        const DIM_REDUCE_INDICES_10: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_11: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_12: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_13: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_14: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_15: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_16: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_17: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_18: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_19: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_20: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_21: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_22: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_23: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        const DIM_REDUCE_INDICES_24: [usize; 8usize] = [
            0usize, 1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize,
        ];
        #[cfg(feature = "verifier_stats")]
        verifier_common::stats::log("GKR COMPRESSION INIT");
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 4usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    24usize,
                    nd_source,
                )?;
            let mut fc_len = 4usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_24,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 24usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 24");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 5usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    23usize,
                    nd_source,
                )?;
            let mut fc_len = 5usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_23,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 23usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 23");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 6usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    22usize,
                    nd_source,
                )?;
            let mut fc_len = 6usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_22,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 22usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 22");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 7usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    21usize,
                    nd_source,
                )?;
            let mut fc_len = 7usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_21,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 21usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 21");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 8usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    20usize,
                    nd_source,
                )?;
            let mut fc_len = 8usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_20,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 20usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 20");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 9usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    19usize,
                    nd_source,
                )?;
            let mut fc_len = 9usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_19,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 19usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 19");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 10usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    18usize,
                    nd_source,
                )?;
            let mut fc_len = 10usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_18,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 18usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 18");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 11usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    17usize,
                    nd_source,
                )?;
            let mut fc_len = 11usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_17,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 17usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 17");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 12usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    16usize,
                    nd_source,
                )?;
            let mut fc_len = 12usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_16,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 16usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 16");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 13usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    15usize,
                    nd_source,
                )?;
            let mut fc_len = 13usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_15,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 15usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 15");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 14usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    14usize,
                    nd_source,
                )?;
            let mut fc_len = 14usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_14,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 14usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 14");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 15usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    13usize,
                    nd_source,
                )?;
            let mut fc_len = 15usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_13,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 13usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 13");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 16usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    12usize,
                    nd_source,
                )?;
            let mut fc_len = 16usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_12,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 12usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 12");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 17usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    11usize,
                    nd_source,
                )?;
            let mut fc_len = 17usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_11,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 11usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 11");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 18usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    10usize,
                    nd_source,
                )?;
            let mut fc_len = 18usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_10,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 10usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 10");
        }
        {
            let initial_claim = dim_reducing_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 19usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    9usize,
                    nd_source,
                )?;
            let mut fc_len = 19usize;
            let data_words = 8usize * 2 * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 2]] = eval_buf.data_as(8usize);
                let f = dim_reducing_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    &DIM_REDUCE_INDICES_9,
                );
                verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, 9usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let mut draw_buf = LazyVec::<BabyBearExt6, 2>::new();
            draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts, draw_buf.spare_capacity_mut());
            unsafe {
                draw_buf.set_len(2);
            }
            let r_last = *draw_buf.get(0);
            let next_batching = *draw_buf.get(1);
            {
                let mut i = fc_len;
                while i > 0 {
                    let coordinate = *state.prev_point.get_unchecked(i - 1);
                    state.prev_point.set_unchecked(i, coordinate);
                    i -= 1;
                }
                state.prev_point.set_unchecked(0, r_last);
            }
            fc_len += 1;
            const DIM_REDUCING_EXTRA_CHALLENGES: usize = 1;
            const DIM_REDUCING_EQ_SIZE: usize = 1 << DIM_REDUCING_EXTRA_CHALLENGES;
            let mut eq2 = LazyVec::<BabyBearExt6, DIM_REDUCING_EQ_SIZE>::new();
            make_eq_poly(&[r_last], &mut eq2);
            let evals: &[[BabyBearExt6; DIM_REDUCING_EQ_SIZE]] = eval_buf.data_as(8usize);
            let eq2_arr: &[BabyBearExt6; DIM_REDUCING_EQ_SIZE] =
                eq2.as_slice().try_into().unwrap_unchecked();
            state.prev_claims.clear();
            for i in 0..8usize {
                let e = evals.get_unchecked(i);
                state.prev_claims.push(dot_eq(e, eq2_arr));
            }
            state.batching_challenge = next_batching;
            state.prev_point.set_len(fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR COMPRESSION LAYER 9");
        }
        {
            let initial_claim = layer_8_compute_claim(
                state.prev_claims.as_array::<8usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 20usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    8usize,
                    nd_source,
                )?;
            let fc_len = 20usize;
            const NUM_AT_POINT_EVALS: usize = 10usize;
            let data_words = NUM_AT_POINT_EVALS * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 1]] = eval_buf.data_as(NUM_AT_POINT_EVALS);
                let f = layer_8_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    lookup_additive_challenge,
                    lookup_alpha,
                    &external_challenges.permutation_argument_linearization_challenges,
                    external_challenges.permutation_argument_additive_part,
                    address_high_bits_shift,
                    &initial_transcript.inits_and_teardowns_top_bits,
                );
                verify_final_step_check::<E>(f[0], final_eq_prefactor, final_claim, 8usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let next_batching = draw_single_field_el(ts);
            fold_standard_claims::<10usize, GKR_ADDRS, GKR_EVAL_BUF>(&eval_buf, state.prev_claims);
            state.batching_challenge = next_batching;
            debug_assert_eq!(state.prev_point.len(), fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR MAIN LAYER 8");
        }
        {
            let initial_claim = layer_7_compute_claim(
                state.prev_claims.as_array::<10usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 20usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    7usize,
                    nd_source,
                )?;
            let fc_len = 20usize;
            const NUM_AT_POINT_EVALS: usize = 14usize;
            let data_words = NUM_AT_POINT_EVALS * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 1]] = eval_buf.data_as(NUM_AT_POINT_EVALS);
                let f = layer_7_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    lookup_additive_challenge,
                    lookup_alpha,
                    &external_challenges.permutation_argument_linearization_challenges,
                    external_challenges.permutation_argument_additive_part,
                    address_high_bits_shift,
                    &initial_transcript.inits_and_teardowns_top_bits,
                );
                verify_final_step_check::<E>(f[0], final_eq_prefactor, final_claim, 7usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let next_batching = draw_single_field_el(ts);
            fold_standard_claims::<14usize, GKR_ADDRS, GKR_EVAL_BUF>(&eval_buf, state.prev_claims);
            state.batching_challenge = next_batching;
            debug_assert_eq!(state.prev_point.len(), fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR MAIN LAYER 7");
        }
        {
            let initial_claim = layer_6_compute_claim(
                state.prev_claims.as_array::<14usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 20usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    6usize,
                    nd_source,
                )?;
            let fc_len = 20usize;
            const NUM_AT_POINT_EVALS: usize = 20usize;
            let data_words = NUM_AT_POINT_EVALS * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 1]] = eval_buf.data_as(NUM_AT_POINT_EVALS);
                let f = layer_6_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    lookup_additive_challenge,
                    lookup_alpha,
                    &external_challenges.permutation_argument_linearization_challenges,
                    external_challenges.permutation_argument_additive_part,
                    address_high_bits_shift,
                    &initial_transcript.inits_and_teardowns_top_bits,
                );
                verify_final_step_check::<E>(f[0], final_eq_prefactor, final_claim, 6usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let next_batching = draw_single_field_el(ts);
            fold_standard_claims::<20usize, GKR_ADDRS, GKR_EVAL_BUF>(&eval_buf, state.prev_claims);
            state.batching_challenge = next_batching;
            debug_assert_eq!(state.prev_point.len(), fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR MAIN LAYER 6");
        }
        {
            let initial_claim = layer_5_compute_claim(
                state.prev_claims.as_array::<20usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 20usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    5usize,
                    nd_source,
                )?;
            let fc_len = 20usize;
            const NUM_AT_POINT_EVALS: usize = 39usize;
            let data_words = NUM_AT_POINT_EVALS * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 1]] = eval_buf.data_as(NUM_AT_POINT_EVALS);
                let f = layer_5_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    lookup_additive_challenge,
                    lookup_alpha,
                    &external_challenges.permutation_argument_linearization_challenges,
                    external_challenges.permutation_argument_additive_part,
                    address_high_bits_shift,
                    &initial_transcript.inits_and_teardowns_top_bits,
                );
                verify_final_step_check::<E>(f[0], final_eq_prefactor, final_claim, 5usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let next_batching = draw_single_field_el(ts);
            fold_standard_claims::<39usize, GKR_ADDRS, GKR_EVAL_BUF>(&eval_buf, state.prev_claims);
            state.batching_challenge = next_batching;
            debug_assert_eq!(state.prev_point.len(), fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR MAIN LAYER 5");
        }
        {
            let initial_claim = layer_4_compute_claim(
                state.prev_claims.as_array::<39usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 20usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    4usize,
                    nd_source,
                )?;
            let fc_len = 20usize;
            const NUM_AT_POINT_EVALS: usize = 73usize;
            let data_words = NUM_AT_POINT_EVALS * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 1]] = eval_buf.data_as(NUM_AT_POINT_EVALS);
                let f = layer_4_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    lookup_additive_challenge,
                    lookup_alpha,
                    &external_challenges.permutation_argument_linearization_challenges,
                    external_challenges.permutation_argument_additive_part,
                    address_high_bits_shift,
                    &initial_transcript.inits_and_teardowns_top_bits,
                );
                verify_final_step_check::<E>(f[0], final_eq_prefactor, final_claim, 4usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let next_batching = draw_single_field_el(ts);
            fold_standard_claims::<73usize, GKR_ADDRS, GKR_EVAL_BUF>(&eval_buf, state.prev_claims);
            state.batching_challenge = next_batching;
            debug_assert_eq!(state.prev_point.len(), fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR MAIN LAYER 4");
        }
        {
            let initial_claim = layer_3_compute_claim(
                state.prev_claims.as_array::<73usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 20usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    3usize,
                    nd_source,
                )?;
            let fc_len = 20usize;
            const NUM_AT_POINT_EVALS: usize = 141usize;
            let data_words = NUM_AT_POINT_EVALS * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 1]] = eval_buf.data_as(NUM_AT_POINT_EVALS);
                let f = layer_3_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    lookup_additive_challenge,
                    lookup_alpha,
                    &external_challenges.permutation_argument_linearization_challenges,
                    external_challenges.permutation_argument_additive_part,
                    address_high_bits_shift,
                    &initial_transcript.inits_and_teardowns_top_bits,
                );
                verify_final_step_check::<E>(f[0], final_eq_prefactor, final_claim, 3usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let next_batching = draw_single_field_el(ts);
            fold_standard_claims::<141usize, GKR_ADDRS, GKR_EVAL_BUF>(&eval_buf, state.prev_claims);
            state.batching_challenge = next_batching;
            debug_assert_eq!(state.prev_point.len(), fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR MAIN LAYER 3");
        }
        {
            let initial_claim = layer_2_compute_claim(
                state.prev_claims.as_array::<141usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 20usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    2usize,
                    nd_source,
                )?;
            let fc_len = 20usize;
            const NUM_AT_POINT_EVALS: usize = 273usize;
            let data_words = NUM_AT_POINT_EVALS * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 1]] = eval_buf.data_as(NUM_AT_POINT_EVALS);
                let f = layer_2_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    lookup_additive_challenge,
                    lookup_alpha,
                    &external_challenges.permutation_argument_linearization_challenges,
                    external_challenges.permutation_argument_additive_part,
                    address_high_bits_shift,
                    &initial_transcript.inits_and_teardowns_top_bits,
                );
                verify_final_step_check::<E>(f[0], final_eq_prefactor, final_claim, 2usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let next_batching = draw_single_field_el(ts);
            fold_standard_claims::<273usize, GKR_ADDRS, GKR_EVAL_BUF>(&eval_buf, state.prev_claims);
            state.batching_challenge = next_batching;
            debug_assert_eq!(state.prev_point.len(), fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR MAIN LAYER 2");
        }
        {
            let initial_claim = layer_1_compute_claim(
                state.prev_claims.as_array::<273usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 20usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    1usize,
                    nd_source,
                )?;
            let fc_len = 20usize;
            const NUM_AT_POINT_EVALS: usize = 539usize;
            let data_words = NUM_AT_POINT_EVALS * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 1]] = eval_buf.data_as(NUM_AT_POINT_EVALS);
                let f = layer_1_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    lookup_additive_challenge,
                    lookup_alpha,
                    &external_challenges.permutation_argument_linearization_challenges,
                    external_challenges.permutation_argument_additive_part,
                    address_high_bits_shift,
                    &initial_transcript.inits_and_teardowns_top_bits,
                );
                verify_final_step_check::<E>(f[0], final_eq_prefactor, final_claim, 1usize)?;
            }
            ts.commit(&mut eval_buf, data_words);
            let next_batching = draw_single_field_el(ts);
            fold_standard_claims::<539usize, GKR_ADDRS, GKR_EVAL_BUF>(&eval_buf, state.prev_claims);
            state.batching_challenge = next_batching;
            debug_assert_eq!(state.prev_point.len(), fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR MAIN LAYER 1");
        }
        {
            let initial_claim = layer_0_compute_claim(
                state.prev_claims.as_array::<539usize>(),
                state.batching_challenge,
            );
            let (final_claim, final_eq_prefactor) =
                verify_sumcheck_rounds::<I, E, 20usize, GKR_COMMIT_BUF>(
                    ts,
                    initial_claim,
                    state.prev_point.as_mut_slice(),
                    0usize,
                    nd_source,
                )?;
            let fc_len = 20usize;
            const NUM_AT_POINT_EVALS: usize = 965usize;
            let data_words = NUM_AT_POINT_EVALS * EXT_DEGREE;
            {
                let mut i = 0;
                while i < data_words {
                    eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                    i += 1;
                }
            }
            {
                let evals: &[[BabyBearExt6; 1]] = eval_buf.data_as(NUM_AT_POINT_EVALS);
                let f = layer_0_final_step_accumulator(
                    evals,
                    state.batching_challenge,
                    lookup_additive_challenge,
                    lookup_alpha,
                    &external_challenges.permutation_argument_linearization_challenges,
                    external_challenges.permutation_argument_additive_part,
                    address_high_bits_shift,
                    &initial_transcript.inits_and_teardowns_top_bits,
                );
                verify_final_step_check::<E>(f[0], final_eq_prefactor, final_claim, 0usize)?;
            }
            const NUM_EXTRA_EVALS: usize = 380usize;
            {
                let mut i = 0;
                while i < NUM_EXTRA_EVALS * EXT_DEGREE {
                    eval_buf.data_write(
                        data_words + i,
                        read_reduced_field_el::<I>(nd_source).as_u32_raw_repr(),
                    );
                    i += 1;
                }
            }
            let mut extra_evals = LazyVec::<BabyBearExt6, NUM_EXTRA_EVALS>::new();
            {
                let slice: &[BabyBearExt6] =
                    unsafe { eval_buf.data_as(NUM_AT_POINT_EVALS + NUM_EXTRA_EVALS) };
                let mut k = NUM_AT_POINT_EVALS;
                while k < NUM_AT_POINT_EVALS + NUM_EXTRA_EVALS {
                    extra_evals.push(unsafe { *slice.get_unchecked(k) });
                    k += 1;
                }
            }
            ts.commit(&mut eval_buf, data_words + NUM_EXTRA_EVALS * EXT_DEGREE);
            let next_batching = draw_single_field_el(ts);
            let final_step_evals: &[[BabyBearExt6; 1]] =
                unsafe { eval_buf.data_as(NUM_AT_POINT_EVALS) };
            state.prev_claims.clear();
            {
                const LAYOUT_KIND: [usize; 1345usize] = [
                    1usize, 1usize, 0usize, 0usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize,
                    1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 0usize, 0usize,
                    0usize, 0usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize,
                    0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize,
                    1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 0usize, 0usize,
                    0usize, 0usize, 1usize, 1usize, 0usize, 0usize, 1usize, 1usize, 0usize, 0usize,
                    0usize, 0usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize,
                    0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize,
                    1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 0usize, 0usize,
                    0usize, 0usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize,
                    0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize,
                    1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 0usize, 0usize,
                    0usize, 0usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize,
                    0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize,
                    1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 0usize, 0usize,
                    0usize, 0usize, 1usize, 1usize, 0usize, 0usize, 0usize, 1usize, 1usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize, 1usize,
                    1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    1usize, 1usize, 1usize, 1usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize,
                    0usize, 0usize, 0usize, 0usize, 0usize,
                ];
                const LAYOUT_POS: [usize; 1345usize] = [
                    320usize, 321usize, 331usize, 332usize, 322usize, 323usize, 333usize, 334usize,
                    335usize, 336usize, 324usize, 325usize, 337usize, 338usize, 339usize, 340usize,
                    326usize, 327usize, 341usize, 342usize, 343usize, 344usize, 328usize, 329usize,
                    345usize, 346usize, 347usize, 348usize, 330usize, 331usize, 349usize, 350usize,
                    351usize, 352usize, 332usize, 333usize, 353usize, 354usize, 355usize, 356usize,
                    334usize, 335usize, 357usize, 358usize, 359usize, 360usize, 336usize, 337usize,
                    361usize, 362usize, 363usize, 364usize, 338usize, 339usize, 365usize, 366usize,
                    340usize, 341usize, 367usize, 368usize, 369usize, 370usize, 342usize, 343usize,
                    371usize, 372usize, 373usize, 374usize, 344usize, 345usize, 375usize, 376usize,
                    377usize, 378usize, 346usize, 347usize, 379usize, 380usize, 381usize, 382usize,
                    348usize, 349usize, 383usize, 384usize, 385usize, 386usize, 350usize, 351usize,
                    387usize, 388usize, 389usize, 390usize, 352usize, 353usize, 391usize, 392usize,
                    393usize, 394usize, 354usize, 355usize, 395usize, 396usize, 397usize, 398usize,
                    356usize, 357usize, 399usize, 400usize, 401usize, 402usize, 358usize, 359usize,
                    403usize, 404usize, 405usize, 406usize, 360usize, 361usize, 407usize, 408usize,
                    409usize, 410usize, 362usize, 363usize, 411usize, 412usize, 413usize, 414usize,
                    364usize, 365usize, 415usize, 416usize, 417usize, 418usize, 366usize, 367usize,
                    419usize, 420usize, 421usize, 422usize, 368usize, 369usize, 423usize, 424usize,
                    425usize, 426usize, 370usize, 371usize, 427usize, 428usize, 429usize, 430usize,
                    372usize, 373usize, 431usize, 432usize, 433usize, 374usize, 375usize, 0usize,
                    1usize, 2usize, 3usize, 4usize, 5usize, 6usize, 7usize, 8usize, 9usize,
                    10usize, 11usize, 12usize, 13usize, 14usize, 15usize, 16usize, 17usize,
                    18usize, 19usize, 20usize, 21usize, 22usize, 23usize, 24usize, 25usize,
                    26usize, 27usize, 28usize, 29usize, 30usize, 31usize, 32usize, 33usize,
                    34usize, 35usize, 36usize, 37usize, 38usize, 39usize, 40usize, 41usize,
                    42usize, 43usize, 44usize, 45usize, 46usize, 47usize, 48usize, 49usize,
                    50usize, 51usize, 52usize, 0usize, 1usize, 2usize, 3usize, 4usize, 5usize,
                    6usize, 7usize, 8usize, 9usize, 10usize, 11usize, 12usize, 13usize, 14usize,
                    15usize, 16usize, 17usize, 18usize, 19usize, 53usize, 54usize, 55usize,
                    56usize, 57usize, 58usize, 20usize, 21usize, 22usize, 23usize, 24usize,
                    25usize, 26usize, 27usize, 28usize, 29usize, 30usize, 31usize, 32usize,
                    33usize, 34usize, 35usize, 59usize, 60usize, 61usize, 62usize, 63usize,
                    64usize, 65usize, 66usize, 67usize, 68usize, 36usize, 37usize, 38usize,
                    39usize, 40usize, 41usize, 42usize, 43usize, 44usize, 45usize, 46usize,
                    47usize, 48usize, 49usize, 50usize, 51usize, 52usize, 53usize, 54usize,
                    55usize, 69usize, 70usize, 71usize, 72usize, 73usize, 74usize, 56usize,
                    57usize, 58usize, 59usize, 60usize, 61usize, 62usize, 63usize, 64usize,
                    65usize, 66usize, 67usize, 68usize, 69usize, 70usize, 71usize, 75usize,
                    76usize, 77usize, 78usize, 79usize, 80usize, 81usize, 82usize, 83usize,
                    84usize, 72usize, 73usize, 74usize, 75usize, 76usize, 77usize, 78usize,
                    79usize, 80usize, 81usize, 82usize, 83usize, 84usize, 85usize, 86usize,
                    87usize, 88usize, 89usize, 90usize, 91usize, 85usize, 86usize, 87usize,
                    88usize, 89usize, 90usize, 92usize, 93usize, 94usize, 95usize, 96usize,
                    97usize, 98usize, 99usize, 100usize, 101usize, 102usize, 103usize, 104usize,
                    105usize, 106usize, 107usize, 91usize, 92usize, 93usize, 94usize, 95usize,
                    96usize, 97usize, 98usize, 99usize, 100usize, 108usize, 109usize, 110usize,
                    111usize, 112usize, 113usize, 114usize, 115usize, 116usize, 117usize, 118usize,
                    119usize, 120usize, 121usize, 122usize, 123usize, 124usize, 125usize, 126usize,
                    127usize, 101usize, 102usize, 103usize, 104usize, 105usize, 106usize, 128usize,
                    129usize, 130usize, 131usize, 132usize, 133usize, 134usize, 135usize, 136usize,
                    137usize, 138usize, 139usize, 140usize, 141usize, 142usize, 143usize, 107usize,
                    108usize, 109usize, 110usize, 111usize, 112usize, 113usize, 114usize, 115usize,
                    116usize, 117usize, 118usize, 144usize, 145usize, 146usize, 147usize, 148usize,
                    149usize, 150usize, 151usize, 152usize, 153usize, 154usize, 155usize, 156usize,
                    157usize, 158usize, 159usize, 160usize, 161usize, 162usize, 163usize, 164usize,
                    165usize, 166usize, 167usize, 168usize, 169usize, 170usize, 171usize, 119usize,
                    120usize, 121usize, 122usize, 123usize, 124usize, 172usize, 173usize, 174usize,
                    175usize, 176usize, 177usize, 178usize, 179usize, 180usize, 181usize, 182usize,
                    183usize, 184usize, 185usize, 186usize, 187usize, 125usize, 126usize, 127usize,
                    128usize, 129usize, 130usize, 131usize, 132usize, 133usize, 134usize, 135usize,
                    136usize, 137usize, 138usize, 139usize, 140usize, 141usize, 142usize, 143usize,
                    144usize, 145usize, 146usize, 147usize, 148usize, 149usize, 150usize, 151usize,
                    152usize, 153usize, 154usize, 155usize, 156usize, 157usize, 158usize, 159usize,
                    160usize, 161usize, 162usize, 163usize, 164usize, 188usize, 189usize, 190usize,
                    191usize, 192usize, 193usize, 194usize, 195usize, 196usize, 197usize, 198usize,
                    199usize, 200usize, 201usize, 202usize, 203usize, 204usize, 205usize, 206usize,
                    207usize, 208usize, 209usize, 210usize, 211usize, 212usize, 213usize, 214usize,
                    215usize, 165usize, 166usize, 167usize, 168usize, 169usize, 170usize, 216usize,
                    217usize, 218usize, 219usize, 220usize, 221usize, 222usize, 223usize, 224usize,
                    225usize, 226usize, 227usize, 228usize, 229usize, 230usize, 231usize, 171usize,
                    172usize, 173usize, 174usize, 175usize, 176usize, 177usize, 178usize, 179usize,
                    180usize, 181usize, 182usize, 183usize, 184usize, 185usize, 186usize, 187usize,
                    188usize, 189usize, 190usize, 191usize, 192usize, 193usize, 194usize, 195usize,
                    196usize, 197usize, 198usize, 199usize, 200usize, 201usize, 202usize, 203usize,
                    204usize, 205usize, 206usize, 207usize, 208usize, 209usize, 210usize, 232usize,
                    233usize, 234usize, 235usize, 236usize, 237usize, 238usize, 239usize, 240usize,
                    241usize, 242usize, 243usize, 244usize, 245usize, 246usize, 247usize, 248usize,
                    249usize, 250usize, 251usize, 252usize, 253usize, 254usize, 255usize, 256usize,
                    257usize, 258usize, 259usize, 211usize, 212usize, 213usize, 214usize, 215usize,
                    216usize, 260usize, 261usize, 262usize, 263usize, 264usize, 265usize, 266usize,
                    267usize, 268usize, 269usize, 270usize, 271usize, 272usize, 273usize, 274usize,
                    275usize, 217usize, 218usize, 219usize, 220usize, 221usize, 222usize, 223usize,
                    224usize, 225usize, 226usize, 227usize, 228usize, 229usize, 230usize, 231usize,
                    232usize, 233usize, 234usize, 235usize, 236usize, 237usize, 238usize, 239usize,
                    240usize, 241usize, 242usize, 243usize, 244usize, 245usize, 246usize, 247usize,
                    248usize, 249usize, 250usize, 251usize, 252usize, 253usize, 254usize, 255usize,
                    256usize, 276usize, 277usize, 278usize, 279usize, 280usize, 281usize, 282usize,
                    283usize, 284usize, 285usize, 286usize, 287usize, 288usize, 289usize, 290usize,
                    291usize, 292usize, 293usize, 294usize, 295usize, 296usize, 297usize, 298usize,
                    299usize, 300usize, 301usize, 302usize, 303usize, 257usize, 258usize, 259usize,
                    260usize, 261usize, 262usize, 304usize, 305usize, 306usize, 307usize, 308usize,
                    309usize, 310usize, 311usize, 312usize, 313usize, 314usize, 315usize, 316usize,
                    317usize, 318usize, 319usize, 263usize, 264usize, 265usize, 266usize, 267usize,
                    268usize, 269usize, 270usize, 271usize, 272usize, 273usize, 274usize, 275usize,
                    276usize, 277usize, 278usize, 279usize, 280usize, 281usize, 282usize, 283usize,
                    284usize, 285usize, 286usize, 287usize, 288usize, 289usize, 290usize, 291usize,
                    292usize, 293usize, 294usize, 295usize, 296usize, 297usize, 298usize, 299usize,
                    300usize, 301usize, 302usize, 303usize, 304usize, 305usize, 306usize, 307usize,
                    308usize, 309usize, 310usize, 311usize, 312usize, 313usize, 314usize, 315usize,
                    316usize, 317usize, 318usize, 319usize, 320usize, 321usize, 322usize, 323usize,
                    324usize, 325usize, 326usize, 327usize, 328usize, 329usize, 330usize, 376usize,
                    377usize, 378usize, 379usize, 434usize, 435usize, 436usize, 437usize, 438usize,
                    439usize, 440usize, 441usize, 442usize, 443usize, 444usize, 445usize, 446usize,
                    447usize, 448usize, 449usize, 450usize, 451usize, 452usize, 453usize, 454usize,
                    455usize, 456usize, 457usize, 458usize, 459usize, 460usize, 461usize, 462usize,
                    463usize, 464usize, 465usize, 466usize, 467usize, 468usize, 469usize, 470usize,
                    471usize, 472usize, 473usize, 474usize, 475usize, 476usize, 477usize, 478usize,
                    479usize, 480usize, 481usize, 482usize, 483usize, 484usize, 485usize, 486usize,
                    487usize, 488usize, 489usize, 490usize, 491usize, 492usize, 493usize, 494usize,
                    495usize, 496usize, 497usize, 498usize, 499usize, 500usize, 501usize, 502usize,
                    503usize, 504usize, 505usize, 506usize, 507usize, 508usize, 509usize, 510usize,
                    511usize, 512usize, 513usize, 514usize, 515usize, 516usize, 517usize, 518usize,
                    519usize, 520usize, 521usize, 522usize, 523usize, 524usize, 525usize, 526usize,
                    527usize, 528usize, 529usize, 530usize, 531usize, 532usize, 533usize, 534usize,
                    535usize, 536usize, 537usize, 538usize, 539usize, 540usize, 541usize, 542usize,
                    543usize, 544usize, 545usize, 546usize, 547usize, 548usize, 549usize, 550usize,
                    551usize, 552usize, 553usize, 554usize, 555usize, 556usize, 557usize, 558usize,
                    559usize, 560usize, 561usize, 562usize, 563usize, 564usize, 565usize, 566usize,
                    567usize, 568usize, 569usize, 570usize, 571usize, 572usize, 573usize, 574usize,
                    575usize, 576usize, 577usize, 578usize, 579usize, 580usize, 581usize, 582usize,
                    583usize, 584usize, 585usize, 586usize, 587usize, 588usize, 589usize, 590usize,
                    591usize, 592usize, 593usize, 594usize, 595usize, 596usize, 597usize, 598usize,
                    599usize, 600usize, 601usize, 602usize, 603usize, 604usize, 605usize, 606usize,
                    607usize, 608usize, 609usize, 610usize, 611usize, 612usize, 613usize, 614usize,
                    615usize, 616usize, 617usize, 618usize, 619usize, 620usize, 621usize, 622usize,
                    623usize, 624usize, 625usize, 626usize, 627usize, 628usize, 629usize, 630usize,
                    631usize, 632usize, 633usize, 634usize, 635usize, 636usize, 637usize, 638usize,
                    639usize, 640usize, 641usize, 642usize, 643usize, 644usize, 645usize, 646usize,
                    647usize, 648usize, 649usize, 650usize, 651usize, 652usize, 653usize, 654usize,
                    655usize, 656usize, 657usize, 658usize, 659usize, 660usize, 661usize, 662usize,
                    663usize, 664usize, 665usize, 666usize, 667usize, 668usize, 669usize, 670usize,
                    671usize, 672usize, 673usize, 674usize, 675usize, 676usize, 677usize, 678usize,
                    679usize, 680usize, 681usize, 682usize, 683usize, 684usize, 685usize, 686usize,
                    687usize, 688usize, 689usize, 690usize, 691usize, 692usize, 693usize, 694usize,
                    695usize, 696usize, 697usize, 698usize, 699usize, 700usize, 701usize, 702usize,
                    703usize, 704usize, 705usize, 706usize, 707usize, 708usize, 709usize, 710usize,
                    711usize, 712usize, 713usize, 714usize, 715usize, 716usize, 717usize, 718usize,
                    719usize, 720usize, 721usize, 722usize, 723usize, 724usize, 725usize, 726usize,
                    727usize, 728usize, 729usize, 730usize, 731usize, 732usize, 733usize, 734usize,
                    735usize, 736usize, 737usize, 738usize, 739usize, 740usize, 741usize, 742usize,
                    743usize, 744usize, 745usize, 746usize, 747usize, 748usize, 749usize, 750usize,
                    751usize, 752usize, 753usize, 754usize, 755usize, 756usize, 757usize, 758usize,
                    759usize, 760usize, 761usize, 762usize, 763usize, 764usize, 765usize, 766usize,
                    767usize, 768usize, 769usize, 770usize, 771usize, 772usize, 773usize, 774usize,
                    775usize, 776usize, 777usize, 778usize, 779usize, 780usize, 781usize, 782usize,
                    783usize, 784usize, 785usize, 786usize, 787usize, 788usize, 789usize, 790usize,
                    791usize, 792usize, 793usize, 794usize, 795usize, 796usize, 797usize, 798usize,
                    799usize, 800usize, 801usize, 802usize, 803usize, 804usize, 805usize, 806usize,
                    807usize, 808usize, 809usize, 810usize, 811usize, 812usize, 813usize, 814usize,
                    815usize, 816usize, 817usize, 818usize, 819usize, 820usize, 821usize, 822usize,
                    823usize, 824usize, 825usize, 826usize, 827usize, 828usize, 829usize, 830usize,
                    831usize, 832usize, 833usize, 834usize, 835usize, 836usize, 837usize, 838usize,
                    839usize, 840usize, 841usize, 842usize, 843usize, 844usize, 845usize, 846usize,
                    847usize, 848usize, 849usize, 850usize, 851usize, 852usize, 853usize, 854usize,
                    855usize, 856usize, 857usize, 858usize, 859usize, 860usize, 861usize, 862usize,
                    863usize, 864usize, 865usize, 866usize, 867usize, 868usize, 869usize, 870usize,
                    871usize, 872usize, 873usize, 874usize, 875usize, 876usize, 877usize, 878usize,
                    879usize, 880usize, 881usize, 882usize, 883usize, 884usize, 885usize, 886usize,
                    887usize, 888usize, 889usize, 890usize, 891usize, 892usize, 893usize, 894usize,
                    895usize, 896usize, 897usize, 898usize, 899usize, 900usize, 901usize, 902usize,
                    903usize, 904usize, 905usize, 906usize, 907usize, 908usize, 909usize, 910usize,
                    911usize, 912usize, 913usize, 914usize, 915usize, 916usize, 917usize, 918usize,
                    919usize, 920usize, 921usize, 922usize, 923usize, 924usize, 925usize, 926usize,
                    927usize, 928usize, 929usize, 930usize, 931usize, 932usize, 933usize, 934usize,
                    935usize, 936usize, 937usize, 938usize, 939usize, 940usize, 941usize, 942usize,
                    943usize, 944usize, 945usize, 946usize, 947usize, 948usize, 949usize, 950usize,
                    951usize, 952usize, 953usize, 954usize, 955usize, 956usize, 957usize, 958usize,
                    959usize, 960usize, 961usize, 962usize, 963usize, 964usize,
                ];
                let mut i = 0usize;
                while i < 1345usize {
                    let kind = unsafe { *LAYOUT_KIND.get_unchecked(i) };
                    let pos = unsafe { *LAYOUT_POS.get_unchecked(i) };
                    let claim: BabyBearExt6 = if kind == 0usize {
                        unsafe { final_step_evals.get_unchecked(pos)[0] }
                    } else {
                        *extra_evals.get(pos)
                    };
                    state.prev_claims.push(claim);
                    i += 1;
                }
            }
            {
                const SC_DESCS: [(usize, u32, usize, usize); 57usize] = [
                    (872usize, 0u32, 0usize, 2usize),
                    (873usize, 1476395013u32, 2usize, 3usize),
                    (874usize, 133099247u32, 5usize, 3usize),
                    (875usize, 1476395013u32, 8usize, 3usize),
                    (876usize, 133099247u32, 11usize, 3usize),
                    (877usize, 1476395013u32, 14usize, 3usize),
                    (878usize, 133099247u32, 17usize, 3usize),
                    (879usize, 1476395013u32, 20usize, 3usize),
                    (880usize, 133099247u32, 23usize, 3usize),
                    (881usize, 1476395013u32, 26usize, 3usize),
                    (882usize, 133099247u32, 29usize, 3usize),
                    (883usize, 1476395013u32, 32usize, 3usize),
                    (884usize, 133099247u32, 35usize, 3usize),
                    (885usize, 1476395013u32, 38usize, 3usize),
                    (886usize, 133099247u32, 41usize, 3usize),
                    (887usize, 1476395013u32, 44usize, 3usize),
                    (888usize, 133099247u32, 47usize, 3usize),
                    (889usize, 1476395013u32, 50usize, 3usize),
                    (890usize, 133099247u32, 53usize, 3usize),
                    (891usize, 1476395013u32, 56usize, 3usize),
                    (892usize, 133099247u32, 59usize, 3usize),
                    (893usize, 1476395013u32, 62usize, 3usize),
                    (894usize, 133099247u32, 65usize, 3usize),
                    (895usize, 1476395013u32, 68usize, 3usize),
                    (896usize, 133099247u32, 71usize, 3usize),
                    (897usize, 1476395013u32, 74usize, 3usize),
                    (898usize, 133099247u32, 77usize, 3usize),
                    (899usize, 1476395013u32, 80usize, 3usize),
                    (900usize, 133099247u32, 83usize, 3usize),
                    (901usize, 1476395013u32, 86usize, 3usize),
                    (902usize, 133099247u32, 89usize, 3usize),
                    (903usize, 1476395013u32, 92usize, 3usize),
                    (904usize, 133099247u32, 95usize, 3usize),
                    (905usize, 1476395013u32, 98usize, 3usize),
                    (906usize, 133099247u32, 101usize, 3usize),
                    (907usize, 1476395013u32, 104usize, 3usize),
                    (908usize, 133099247u32, 107usize, 3usize),
                    (909usize, 1476395013u32, 110usize, 3usize),
                    (910usize, 133099247u32, 113usize, 3usize),
                    (911usize, 1476395013u32, 116usize, 3usize),
                    (912usize, 133099247u32, 119usize, 3usize),
                    (913usize, 1476395013u32, 122usize, 3usize),
                    (914usize, 133099247u32, 125usize, 3usize),
                    (915usize, 1476395013u32, 128usize, 3usize),
                    (916usize, 133099247u32, 131usize, 3usize),
                    (917usize, 1476395013u32, 134usize, 3usize),
                    (918usize, 133099247u32, 137usize, 3usize),
                    (919usize, 1476395013u32, 140usize, 3usize),
                    (920usize, 133099247u32, 143usize, 3usize),
                    (921usize, 1476395013u32, 146usize, 3usize),
                    (922usize, 133099247u32, 149usize, 3usize),
                    (923usize, 1476395013u32, 152usize, 3usize),
                    (924usize, 133099247u32, 155usize, 3usize),
                    (925usize, 1476395013u32, 158usize, 3usize),
                    (926usize, 133099247u32, 161usize, 3usize),
                    (927usize, 0u32, 164usize, 1usize),
                    (928usize, 0u32, 165usize, 1usize),
                ];
                const SC_TERMS: [(u32, usize); 166usize] = [
                    (1073741824u32, 157usize),
                    (939524097u32, 156usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 0usize),
                    (133099247u32, 780usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 1usize),
                    (1744830467u32, 780usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 4usize),
                    (133099247u32, 781usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 5usize),
                    (1744830467u32, 781usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 10usize),
                    (133099247u32, 782usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 11usize),
                    (1744830467u32, 782usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 16usize),
                    (133099247u32, 783usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 17usize),
                    (1744830467u32, 783usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 22usize),
                    (133099247u32, 784usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 23usize),
                    (1744830467u32, 784usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 28usize),
                    (133099247u32, 785usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 29usize),
                    (1744830467u32, 785usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 34usize),
                    (133099247u32, 786usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 35usize),
                    (1744830467u32, 786usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 40usize),
                    (133099247u32, 787usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 41usize),
                    (1744830467u32, 787usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 46usize),
                    (133099247u32, 788usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 47usize),
                    (1744830467u32, 788usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 52usize),
                    (133099247u32, 789usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 53usize),
                    (1744830467u32, 789usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 56usize),
                    (133099247u32, 790usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 57usize),
                    (1744830467u32, 790usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 62usize),
                    (133099247u32, 791usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 63usize),
                    (1744830467u32, 791usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 68usize),
                    (133099247u32, 792usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 69usize),
                    (1744830467u32, 792usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 74usize),
                    (133099247u32, 793usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 75usize),
                    (1744830467u32, 793usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 80usize),
                    (133099247u32, 794usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 81usize),
                    (1744830467u32, 794usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 86usize),
                    (133099247u32, 795usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 87usize),
                    (1744830467u32, 795usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 92usize),
                    (133099247u32, 796usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 93usize),
                    (1744830467u32, 796usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 98usize),
                    (133099247u32, 797usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 99usize),
                    (1744830467u32, 797usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 104usize),
                    (133099247u32, 798usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 105usize),
                    (1744830467u32, 798usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 110usize),
                    (133099247u32, 799usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 111usize),
                    (1744830467u32, 799usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 116usize),
                    (133099247u32, 800usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 117usize),
                    (1744830467u32, 800usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 122usize),
                    (133099247u32, 801usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 123usize),
                    (1744830467u32, 801usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 128usize),
                    (133099247u32, 802usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 129usize),
                    (1744830467u32, 802usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 134usize),
                    (133099247u32, 803usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 135usize),
                    (1744830467u32, 803usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 140usize),
                    (133099247u32, 804usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 141usize),
                    (1744830467u32, 804usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 146usize),
                    (133099247u32, 805usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 147usize),
                    (1744830467u32, 805usize),
                    (1744830467u32, 157usize),
                    (268435454u32, 152usize),
                    (133099247u32, 806usize),
                    (1744830467u32, 158usize),
                    (268435454u32, 153usize),
                    (1744830467u32, 806usize),
                    (134217728u32, 2usize),
                    (67108864u32, 54usize),
                ];
                let mut _sc = 0;
                while _sc < 57usize {
                    let (cached_idx, constant, term_start, term_count) = SC_DESCS[_sc];
                    let mut expected: BabyBearExt6 =
                        BabyBearExt6::from_base(BabyBearField::from_reduced_raw_repr(constant));
                    let mut _t = 0;
                    while _t < term_count {
                        let (coeff, dep_idx) = SC_TERMS[term_start + _t];
                        let mut t = *state.prev_claims.get_unchecked(dep_idx);
                        field_ops::mul_assign_by_base(
                            &mut t,
                            &BabyBearField::from_reduced_raw_repr(coeff),
                        );
                        field_ops::add_assign(&mut expected, &t);
                        _t += 1;
                    }
                    let cached = *state.prev_claims.get_unchecked(cached_idx);
                    if expected != cached {
                        return Err(E::gkr_single_lookup_cache_relation_failed(0usize, _sc));
                    }
                    _sc += 1;
                }
            }
            {
                const VL_DESCS: [(usize, usize, usize); 415usize] = [
                    (929usize, 0usize, 4usize),
                    (931usize, 4usize, 4usize),
                    (932usize, 8usize, 4usize),
                    (933usize, 12usize, 4usize),
                    (934usize, 16usize, 4usize),
                    (935usize, 20usize, 4usize),
                    (936usize, 24usize, 4usize),
                    (937usize, 28usize, 4usize),
                    (938usize, 32usize, 4usize),
                    (939usize, 36usize, 4usize),
                    (940usize, 40usize, 4usize),
                    (941usize, 44usize, 4usize),
                    (942usize, 48usize, 4usize),
                    (943usize, 52usize, 4usize),
                    (944usize, 56usize, 4usize),
                    (945usize, 60usize, 4usize),
                    (946usize, 64usize, 4usize),
                    (947usize, 68usize, 4usize),
                    (948usize, 72usize, 4usize),
                    (949usize, 76usize, 4usize),
                    (950usize, 80usize, 4usize),
                    (951usize, 84usize, 4usize),
                    (952usize, 88usize, 4usize),
                    (953usize, 92usize, 4usize),
                    (954usize, 96usize, 4usize),
                    (955usize, 100usize, 4usize),
                    (956usize, 104usize, 4usize),
                    (957usize, 108usize, 4usize),
                    (958usize, 112usize, 4usize),
                    (959usize, 116usize, 4usize),
                    (960usize, 120usize, 4usize),
                    (961usize, 124usize, 4usize),
                    (962usize, 128usize, 4usize),
                    (963usize, 132usize, 4usize),
                    (964usize, 136usize, 4usize),
                    (965usize, 140usize, 4usize),
                    (966usize, 144usize, 4usize),
                    (967usize, 148usize, 4usize),
                    (968usize, 152usize, 4usize),
                    (969usize, 156usize, 4usize),
                    (970usize, 160usize, 4usize),
                    (971usize, 164usize, 4usize),
                    (972usize, 168usize, 4usize),
                    (973usize, 172usize, 4usize),
                    (974usize, 176usize, 4usize),
                    (975usize, 180usize, 4usize),
                    (976usize, 184usize, 4usize),
                    (977usize, 188usize, 4usize),
                    (978usize, 192usize, 4usize),
                    (979usize, 196usize, 4usize),
                    (980usize, 200usize, 4usize),
                    (981usize, 204usize, 4usize),
                    (982usize, 208usize, 4usize),
                    (983usize, 212usize, 4usize),
                    (984usize, 216usize, 4usize),
                    (985usize, 220usize, 4usize),
                    (986usize, 224usize, 4usize),
                    (987usize, 228usize, 4usize),
                    (988usize, 232usize, 4usize),
                    (989usize, 236usize, 4usize),
                    (990usize, 240usize, 4usize),
                    (991usize, 244usize, 4usize),
                    (992usize, 248usize, 4usize),
                    (993usize, 252usize, 4usize),
                    (994usize, 256usize, 4usize),
                    (995usize, 260usize, 4usize),
                    (996usize, 264usize, 4usize),
                    (997usize, 268usize, 4usize),
                    (998usize, 272usize, 4usize),
                    (999usize, 276usize, 4usize),
                    (1000usize, 280usize, 4usize),
                    (1001usize, 284usize, 4usize),
                    (1002usize, 288usize, 4usize),
                    (1003usize, 292usize, 4usize),
                    (1004usize, 296usize, 4usize),
                    (1005usize, 300usize, 4usize),
                    (1006usize, 304usize, 4usize),
                    (1007usize, 308usize, 4usize),
                    (1008usize, 312usize, 4usize),
                    (1009usize, 316usize, 4usize),
                    (1010usize, 320usize, 4usize),
                    (1011usize, 324usize, 4usize),
                    (1012usize, 328usize, 4usize),
                    (1013usize, 332usize, 4usize),
                    (1014usize, 336usize, 4usize),
                    (1015usize, 340usize, 4usize),
                    (1016usize, 344usize, 4usize),
                    (1017usize, 348usize, 4usize),
                    (1018usize, 352usize, 4usize),
                    (1019usize, 356usize, 4usize),
                    (1020usize, 360usize, 4usize),
                    (1021usize, 364usize, 4usize),
                    (1022usize, 368usize, 4usize),
                    (1023usize, 372usize, 4usize),
                    (1024usize, 376usize, 4usize),
                    (1025usize, 380usize, 4usize),
                    (1026usize, 384usize, 4usize),
                    (1027usize, 388usize, 4usize),
                    (1028usize, 392usize, 4usize),
                    (1029usize, 396usize, 4usize),
                    (1030usize, 400usize, 4usize),
                    (1031usize, 404usize, 4usize),
                    (1032usize, 408usize, 4usize),
                    (1033usize, 412usize, 4usize),
                    (1034usize, 416usize, 4usize),
                    (1035usize, 420usize, 4usize),
                    (1036usize, 424usize, 4usize),
                    (1037usize, 428usize, 4usize),
                    (1038usize, 432usize, 4usize),
                    (1039usize, 436usize, 4usize),
                    (1040usize, 440usize, 4usize),
                    (1041usize, 444usize, 4usize),
                    (1042usize, 448usize, 4usize),
                    (1043usize, 452usize, 4usize),
                    (1044usize, 456usize, 4usize),
                    (1045usize, 460usize, 4usize),
                    (1046usize, 464usize, 4usize),
                    (1047usize, 468usize, 4usize),
                    (1048usize, 472usize, 4usize),
                    (1049usize, 476usize, 4usize),
                    (1050usize, 480usize, 4usize),
                    (1051usize, 484usize, 4usize),
                    (1052usize, 488usize, 4usize),
                    (1053usize, 492usize, 4usize),
                    (1054usize, 496usize, 4usize),
                    (1055usize, 500usize, 4usize),
                    (1056usize, 504usize, 4usize),
                    (1057usize, 508usize, 4usize),
                    (1058usize, 512usize, 4usize),
                    (1059usize, 516usize, 4usize),
                    (1060usize, 520usize, 4usize),
                    (1061usize, 524usize, 4usize),
                    (1062usize, 528usize, 4usize),
                    (1063usize, 532usize, 4usize),
                    (1064usize, 536usize, 4usize),
                    (1065usize, 540usize, 4usize),
                    (1066usize, 544usize, 4usize),
                    (1067usize, 548usize, 4usize),
                    (1068usize, 552usize, 4usize),
                    (1069usize, 556usize, 4usize),
                    (1070usize, 560usize, 4usize),
                    (1071usize, 564usize, 4usize),
                    (1072usize, 568usize, 4usize),
                    (1073usize, 572usize, 4usize),
                    (1074usize, 576usize, 4usize),
                    (1075usize, 580usize, 4usize),
                    (1076usize, 584usize, 4usize),
                    (1077usize, 588usize, 4usize),
                    (1078usize, 592usize, 4usize),
                    (1079usize, 596usize, 4usize),
                    (1080usize, 600usize, 4usize),
                    (1081usize, 604usize, 4usize),
                    (1082usize, 608usize, 4usize),
                    (1083usize, 612usize, 4usize),
                    (1084usize, 616usize, 4usize),
                    (1085usize, 620usize, 4usize),
                    (1086usize, 624usize, 4usize),
                    (1087usize, 628usize, 4usize),
                    (1088usize, 632usize, 4usize),
                    (1089usize, 636usize, 4usize),
                    (1090usize, 640usize, 4usize),
                    (1091usize, 644usize, 4usize),
                    (1092usize, 648usize, 4usize),
                    (1093usize, 652usize, 4usize),
                    (1094usize, 656usize, 4usize),
                    (1095usize, 660usize, 4usize),
                    (1096usize, 664usize, 4usize),
                    (1097usize, 668usize, 4usize),
                    (1098usize, 672usize, 4usize),
                    (1099usize, 676usize, 4usize),
                    (1100usize, 680usize, 4usize),
                    (1101usize, 684usize, 4usize),
                    (1102usize, 688usize, 4usize),
                    (1103usize, 692usize, 4usize),
                    (1104usize, 696usize, 4usize),
                    (1105usize, 700usize, 4usize),
                    (1106usize, 704usize, 4usize),
                    (1107usize, 708usize, 4usize),
                    (1108usize, 712usize, 4usize),
                    (1109usize, 716usize, 4usize),
                    (1110usize, 720usize, 4usize),
                    (1111usize, 724usize, 4usize),
                    (1112usize, 728usize, 4usize),
                    (1113usize, 732usize, 4usize),
                    (1114usize, 736usize, 4usize),
                    (1115usize, 740usize, 4usize),
                    (1116usize, 744usize, 4usize),
                    (1117usize, 748usize, 4usize),
                    (1118usize, 752usize, 4usize),
                    (1119usize, 756usize, 4usize),
                    (1120usize, 760usize, 4usize),
                    (1121usize, 764usize, 4usize),
                    (1122usize, 768usize, 4usize),
                    (1123usize, 772usize, 4usize),
                    (1124usize, 776usize, 4usize),
                    (1125usize, 780usize, 4usize),
                    (1126usize, 784usize, 4usize),
                    (1127usize, 788usize, 4usize),
                    (1128usize, 792usize, 4usize),
                    (1129usize, 796usize, 4usize),
                    (1130usize, 800usize, 4usize),
                    (1131usize, 804usize, 4usize),
                    (1132usize, 808usize, 4usize),
                    (1133usize, 812usize, 4usize),
                    (1134usize, 816usize, 4usize),
                    (1135usize, 820usize, 4usize),
                    (1136usize, 824usize, 4usize),
                    (1137usize, 828usize, 4usize),
                    (1138usize, 832usize, 4usize),
                    (1139usize, 836usize, 4usize),
                    (1140usize, 840usize, 4usize),
                    (1141usize, 844usize, 4usize),
                    (1142usize, 848usize, 4usize),
                    (1143usize, 852usize, 4usize),
                    (1144usize, 856usize, 4usize),
                    (1145usize, 860usize, 4usize),
                    (1146usize, 864usize, 4usize),
                    (1147usize, 868usize, 4usize),
                    (1148usize, 872usize, 4usize),
                    (1149usize, 876usize, 4usize),
                    (1150usize, 880usize, 4usize),
                    (1151usize, 884usize, 4usize),
                    (1152usize, 888usize, 4usize),
                    (1153usize, 892usize, 4usize),
                    (1154usize, 896usize, 4usize),
                    (1155usize, 900usize, 4usize),
                    (1156usize, 904usize, 4usize),
                    (1157usize, 908usize, 4usize),
                    (1158usize, 912usize, 4usize),
                    (1159usize, 916usize, 4usize),
                    (1160usize, 920usize, 4usize),
                    (1161usize, 924usize, 4usize),
                    (1162usize, 928usize, 4usize),
                    (1163usize, 932usize, 4usize),
                    (1164usize, 936usize, 4usize),
                    (1165usize, 940usize, 4usize),
                    (1166usize, 944usize, 4usize),
                    (1167usize, 948usize, 4usize),
                    (1168usize, 952usize, 4usize),
                    (1169usize, 956usize, 4usize),
                    (1170usize, 960usize, 4usize),
                    (1171usize, 964usize, 4usize),
                    (1172usize, 968usize, 4usize),
                    (1173usize, 972usize, 4usize),
                    (1174usize, 976usize, 4usize),
                    (1175usize, 980usize, 4usize),
                    (1176usize, 984usize, 4usize),
                    (1177usize, 988usize, 4usize),
                    (1178usize, 992usize, 4usize),
                    (1179usize, 996usize, 4usize),
                    (1180usize, 1000usize, 4usize),
                    (1181usize, 1004usize, 4usize),
                    (1182usize, 1008usize, 4usize),
                    (1183usize, 1012usize, 4usize),
                    (1184usize, 1016usize, 4usize),
                    (1185usize, 1020usize, 4usize),
                    (1186usize, 1024usize, 4usize),
                    (1187usize, 1028usize, 4usize),
                    (1188usize, 1032usize, 4usize),
                    (1189usize, 1036usize, 4usize),
                    (1190usize, 1040usize, 4usize),
                    (1191usize, 1044usize, 4usize),
                    (1192usize, 1048usize, 4usize),
                    (1193usize, 1052usize, 4usize),
                    (1194usize, 1056usize, 4usize),
                    (1195usize, 1060usize, 4usize),
                    (1196usize, 1064usize, 4usize),
                    (1197usize, 1068usize, 4usize),
                    (1198usize, 1072usize, 4usize),
                    (1199usize, 1076usize, 4usize),
                    (1200usize, 1080usize, 4usize),
                    (1201usize, 1084usize, 4usize),
                    (1202usize, 1088usize, 4usize),
                    (1203usize, 1092usize, 4usize),
                    (1204usize, 1096usize, 4usize),
                    (1205usize, 1100usize, 4usize),
                    (1206usize, 1104usize, 4usize),
                    (1207usize, 1108usize, 4usize),
                    (1208usize, 1112usize, 4usize),
                    (1209usize, 1116usize, 4usize),
                    (1210usize, 1120usize, 4usize),
                    (1211usize, 1124usize, 4usize),
                    (1212usize, 1128usize, 4usize),
                    (1213usize, 1132usize, 4usize),
                    (1214usize, 1136usize, 4usize),
                    (1215usize, 1140usize, 4usize),
                    (1216usize, 1144usize, 4usize),
                    (1217usize, 1148usize, 4usize),
                    (1218usize, 1152usize, 4usize),
                    (1219usize, 1156usize, 4usize),
                    (1220usize, 1160usize, 4usize),
                    (1221usize, 1164usize, 4usize),
                    (1222usize, 1168usize, 4usize),
                    (1223usize, 1172usize, 4usize),
                    (1224usize, 1176usize, 4usize),
                    (1225usize, 1180usize, 4usize),
                    (1226usize, 1184usize, 4usize),
                    (1227usize, 1188usize, 4usize),
                    (1228usize, 1192usize, 4usize),
                    (1229usize, 1196usize, 4usize),
                    (1230usize, 1200usize, 4usize),
                    (1231usize, 1204usize, 4usize),
                    (1232usize, 1208usize, 4usize),
                    (1233usize, 1212usize, 4usize),
                    (1234usize, 1216usize, 4usize),
                    (1235usize, 1220usize, 4usize),
                    (1236usize, 1224usize, 4usize),
                    (1237usize, 1228usize, 4usize),
                    (1238usize, 1232usize, 4usize),
                    (1239usize, 1236usize, 4usize),
                    (1240usize, 1240usize, 4usize),
                    (1241usize, 1244usize, 4usize),
                    (1242usize, 1248usize, 4usize),
                    (1243usize, 1252usize, 4usize),
                    (1244usize, 1256usize, 4usize),
                    (1245usize, 1260usize, 4usize),
                    (1246usize, 1264usize, 4usize),
                    (1247usize, 1268usize, 4usize),
                    (1248usize, 1272usize, 4usize),
                    (1249usize, 1276usize, 4usize),
                    (1250usize, 1280usize, 4usize),
                    (1251usize, 1284usize, 4usize),
                    (1252usize, 1288usize, 4usize),
                    (1253usize, 1292usize, 4usize),
                    (1254usize, 1296usize, 4usize),
                    (1255usize, 1300usize, 4usize),
                    (1256usize, 1304usize, 4usize),
                    (1257usize, 1308usize, 4usize),
                    (1258usize, 1312usize, 4usize),
                    (1259usize, 1316usize, 4usize),
                    (1260usize, 1320usize, 4usize),
                    (1261usize, 1324usize, 4usize),
                    (1262usize, 1328usize, 4usize),
                    (1263usize, 1332usize, 4usize),
                    (1264usize, 1336usize, 4usize),
                    (1265usize, 1340usize, 4usize),
                    (1266usize, 1344usize, 4usize),
                    (1267usize, 1348usize, 4usize),
                    (1268usize, 1352usize, 4usize),
                    (1269usize, 1356usize, 4usize),
                    (1270usize, 1360usize, 4usize),
                    (1271usize, 1364usize, 4usize),
                    (1272usize, 1368usize, 4usize),
                    (1273usize, 1372usize, 4usize),
                    (1274usize, 1376usize, 4usize),
                    (1275usize, 1380usize, 4usize),
                    (1276usize, 1384usize, 4usize),
                    (1277usize, 1388usize, 4usize),
                    (1278usize, 1392usize, 4usize),
                    (1279usize, 1396usize, 4usize),
                    (1280usize, 1400usize, 4usize),
                    (1281usize, 1404usize, 4usize),
                    (1282usize, 1408usize, 4usize),
                    (1283usize, 1412usize, 4usize),
                    (1284usize, 1416usize, 4usize),
                    (1285usize, 1420usize, 4usize),
                    (1286usize, 1424usize, 4usize),
                    (1287usize, 1428usize, 4usize),
                    (1288usize, 1432usize, 4usize),
                    (1289usize, 1436usize, 4usize),
                    (1290usize, 1440usize, 4usize),
                    (1291usize, 1444usize, 4usize),
                    (1292usize, 1448usize, 4usize),
                    (1293usize, 1452usize, 4usize),
                    (1294usize, 1456usize, 4usize),
                    (1295usize, 1460usize, 4usize),
                    (1296usize, 1464usize, 4usize),
                    (1297usize, 1468usize, 4usize),
                    (1298usize, 1472usize, 4usize),
                    (1299usize, 1476usize, 4usize),
                    (1300usize, 1480usize, 4usize),
                    (1301usize, 1484usize, 4usize),
                    (1302usize, 1488usize, 4usize),
                    (1303usize, 1492usize, 4usize),
                    (1304usize, 1496usize, 4usize),
                    (1305usize, 1500usize, 4usize),
                    (1306usize, 1504usize, 4usize),
                    (1307usize, 1508usize, 4usize),
                    (1308usize, 1512usize, 4usize),
                    (1309usize, 1516usize, 4usize),
                    (1310usize, 1520usize, 4usize),
                    (1311usize, 1524usize, 4usize),
                    (1312usize, 1528usize, 4usize),
                    (1313usize, 1532usize, 4usize),
                    (1314usize, 1536usize, 4usize),
                    (1315usize, 1540usize, 4usize),
                    (1316usize, 1544usize, 4usize),
                    (1317usize, 1548usize, 4usize),
                    (1318usize, 1552usize, 4usize),
                    (1319usize, 1556usize, 4usize),
                    (1320usize, 1560usize, 4usize),
                    (1321usize, 1564usize, 4usize),
                    (1322usize, 1568usize, 4usize),
                    (1323usize, 1572usize, 4usize),
                    (1324usize, 1576usize, 4usize),
                    (1325usize, 1580usize, 4usize),
                    (1326usize, 1584usize, 4usize),
                    (1327usize, 1588usize, 4usize),
                    (1328usize, 1592usize, 4usize),
                    (1329usize, 1596usize, 4usize),
                    (1330usize, 1600usize, 4usize),
                    (1331usize, 1604usize, 4usize),
                    (1332usize, 1608usize, 4usize),
                    (1333usize, 1612usize, 4usize),
                    (1334usize, 1616usize, 4usize),
                    (1335usize, 1620usize, 4usize),
                    (1336usize, 1624usize, 4usize),
                    (1337usize, 1628usize, 4usize),
                    (1338usize, 1632usize, 4usize),
                    (1339usize, 1636usize, 4usize),
                    (1340usize, 1640usize, 4usize),
                    (1341usize, 1644usize, 4usize),
                    (1342usize, 1648usize, 4usize),
                    (1343usize, 1652usize, 4usize),
                    (1344usize, 1656usize, 4usize),
                ];
                #[allow(clippy::large_const_arrays)]
                const VL_COLS: [(u32, usize, usize); 1660usize] = [
                    (0u32, 0usize, 1usize),
                    (1879047922u32, 1usize, 0usize),
                    (0u32, 1usize, 1usize),
                    (1879048178u32, 2usize, 0usize),
                    (0u32, 2usize, 2usize),
                    (1879047922u32, 4usize, 0usize),
                    (0u32, 4usize, 1usize),
                    (1879048178u32, 5usize, 0usize),
                    (0u32, 5usize, 1usize),
                    (1879047922u32, 6usize, 0usize),
                    (0u32, 6usize, 1usize),
                    (1879048178u32, 7usize, 0usize),
                    (0u32, 7usize, 2usize),
                    (1879047922u32, 9usize, 0usize),
                    (0u32, 9usize, 1usize),
                    (1879048178u32, 10usize, 0usize),
                    (0u32, 10usize, 1usize),
                    (805306362u32, 11usize, 0usize),
                    (0u32, 11usize, 1usize),
                    (1879048178u32, 12usize, 0usize),
                    (0u32, 12usize, 2usize),
                    (805306362u32, 14usize, 0usize),
                    (0u32, 14usize, 1usize),
                    (1879048178u32, 15usize, 0usize),
                    (0u32, 15usize, 1usize),
                    (805306362u32, 16usize, 0usize),
                    (0u32, 16usize, 1usize),
                    (1879048178u32, 17usize, 0usize),
                    (0u32, 17usize, 2usize),
                    (805306362u32, 19usize, 0usize),
                    (0u32, 19usize, 1usize),
                    (1879048178u32, 20usize, 0usize),
                    (0u32, 20usize, 1usize),
                    (1879048178u32, 21usize, 0usize),
                    (0u32, 21usize, 1usize),
                    (1879048178u32, 22usize, 0usize),
                    (0u32, 22usize, 2usize),
                    (1879048178u32, 24usize, 0usize),
                    (0u32, 24usize, 1usize),
                    (1879048178u32, 25usize, 0usize),
                    (0u32, 25usize, 1usize),
                    (1879048178u32, 26usize, 0usize),
                    (0u32, 26usize, 1usize),
                    (1879048178u32, 27usize, 0usize),
                    (0u32, 27usize, 2usize),
                    (1879048178u32, 29usize, 0usize),
                    (0u32, 29usize, 1usize),
                    (1879048178u32, 30usize, 0usize),
                    (0u32, 30usize, 3usize),
                    (0u32, 33usize, 3usize),
                    (0u32, 36usize, 1usize),
                    (1073741816u32, 37usize, 0usize),
                    (0u32, 37usize, 4usize),
                    (0u32, 41usize, 4usize),
                    (0u32, 45usize, 1usize),
                    (1073741816u32, 46usize, 0usize),
                    (0u32, 46usize, 3usize),
                    (0u32, 49usize, 3usize),
                    (0u32, 52usize, 1usize),
                    (1073741816u32, 53usize, 0usize),
                    (0u32, 53usize, 4usize),
                    (0u32, 57usize, 4usize),
                    (0u32, 61usize, 1usize),
                    (1073741816u32, 62usize, 0usize),
                    (0u32, 62usize, 1usize),
                    (0u32, 63usize, 3usize),
                    (0u32, 66usize, 1usize),
                    (1073741816u32, 67usize, 0usize),
                    (0u32, 67usize, 1usize),
                    (0u32, 68usize, 4usize),
                    (0u32, 72usize, 1usize),
                    (1073741816u32, 73usize, 0usize),
                    (0u32, 73usize, 1usize),
                    (0u32, 74usize, 3usize),
                    (0u32, 77usize, 1usize),
                    (1073741816u32, 78usize, 0usize),
                    (0u32, 78usize, 1usize),
                    (0u32, 79usize, 3usize),
                    (0u32, 82usize, 1usize),
                    (1073741816u32, 83usize, 0usize),
                    (0u32, 83usize, 1usize),
                    (268435454u32, 84usize, 0usize),
                    (0u32, 84usize, 1usize),
                    (1879048178u32, 85usize, 0usize),
                    (0u32, 85usize, 2usize),
                    (268435454u32, 87usize, 0usize),
                    (0u32, 87usize, 1usize),
                    (1879048178u32, 88usize, 0usize),
                    (0u32, 88usize, 1usize),
                    (268435454u32, 89usize, 0usize),
                    (0u32, 89usize, 1usize),
                    (1879048178u32, 90usize, 0usize),
                    (0u32, 90usize, 2usize),
                    (268435454u32, 92usize, 0usize),
                    (0u32, 92usize, 1usize),
                    (1879048178u32, 93usize, 0usize),
                    (0u32, 93usize, 1usize),
                    (1879048178u32, 94usize, 0usize),
                    (0u32, 94usize, 1usize),
                    (1879048178u32, 95usize, 0usize),
                    (0u32, 95usize, 2usize),
                    (1879048178u32, 97usize, 0usize),
                    (0u32, 97usize, 1usize),
                    (1879048178u32, 98usize, 0usize),
                    (0u32, 98usize, 1usize),
                    (1879048178u32, 99usize, 0usize),
                    (0u32, 99usize, 1usize),
                    (1879048178u32, 100usize, 0usize),
                    (0u32, 100usize, 2usize),
                    (1879048178u32, 102usize, 0usize),
                    (0u32, 102usize, 1usize),
                    (1879048178u32, 103usize, 0usize),
                    (0u32, 103usize, 1usize),
                    (805306362u32, 104usize, 0usize),
                    (0u32, 104usize, 1usize),
                    (1879048178u32, 105usize, 0usize),
                    (0u32, 105usize, 2usize),
                    (805306362u32, 107usize, 0usize),
                    (0u32, 107usize, 1usize),
                    (1879048178u32, 108usize, 0usize),
                    (0u32, 108usize, 1usize),
                    (805306362u32, 109usize, 0usize),
                    (0u32, 109usize, 1usize),
                    (1879048178u32, 110usize, 0usize),
                    (0u32, 110usize, 2usize),
                    (805306362u32, 112usize, 0usize),
                    (0u32, 112usize, 1usize),
                    (1879048178u32, 113usize, 0usize),
                    (0u32, 113usize, 3usize),
                    (0u32, 116usize, 3usize),
                    (0u32, 119usize, 1usize),
                    (1073741816u32, 120usize, 0usize),
                    (0u32, 120usize, 4usize),
                    (0u32, 124usize, 4usize),
                    (0u32, 128usize, 1usize),
                    (1073741816u32, 129usize, 0usize),
                    (0u32, 129usize, 3usize),
                    (0u32, 132usize, 3usize),
                    (0u32, 135usize, 1usize),
                    (1073741816u32, 136usize, 0usize),
                    (0u32, 136usize, 4usize),
                    (0u32, 140usize, 4usize),
                    (0u32, 144usize, 1usize),
                    (1073741816u32, 145usize, 0usize),
                    (0u32, 145usize, 1usize),
                    (0u32, 146usize, 4usize),
                    (0u32, 150usize, 1usize),
                    (1073741816u32, 151usize, 0usize),
                    (0u32, 151usize, 1usize),
                    (0u32, 152usize, 3usize),
                    (0u32, 155usize, 1usize),
                    (1073741816u32, 156usize, 0usize),
                    (0u32, 156usize, 1usize),
                    (0u32, 157usize, 3usize),
                    (0u32, 160usize, 1usize),
                    (1073741816u32, 161usize, 0usize),
                    (0u32, 161usize, 1usize),
                    (0u32, 162usize, 0usize),
                    (0u32, 162usize, 1usize),
                    (1073741816u32, 163usize, 0usize),
                    (0u32, 163usize, 1usize),
                    (1879048178u32, 164usize, 0usize),
                    (0u32, 164usize, 1usize),
                    (1879048178u32, 165usize, 0usize),
                    (0u32, 165usize, 1usize),
                    (1879048178u32, 166usize, 0usize),
                    (0u32, 166usize, 1usize),
                    (1879048178u32, 167usize, 0usize),
                    (0u32, 167usize, 1usize),
                    (1879047922u32, 168usize, 0usize),
                    (0u32, 168usize, 1usize),
                    (1879048178u32, 169usize, 0usize),
                    (0u32, 169usize, 2usize),
                    (1879047922u32, 171usize, 0usize),
                    (0u32, 171usize, 1usize),
                    (1879048178u32, 172usize, 0usize),
                    (0u32, 172usize, 1usize),
                    (1879047922u32, 173usize, 0usize),
                    (0u32, 173usize, 1usize),
                    (1879048178u32, 174usize, 0usize),
                    (0u32, 174usize, 2usize),
                    (1879047922u32, 176usize, 0usize),
                    (0u32, 176usize, 1usize),
                    (1879048178u32, 177usize, 0usize),
                    (0u32, 177usize, 1usize),
                    (805306362u32, 178usize, 0usize),
                    (0u32, 178usize, 1usize),
                    (1879048178u32, 179usize, 0usize),
                    (0u32, 179usize, 2usize),
                    (805306362u32, 181usize, 0usize),
                    (0u32, 181usize, 1usize),
                    (1879048178u32, 182usize, 0usize),
                    (0u32, 182usize, 1usize),
                    (805306362u32, 183usize, 0usize),
                    (0u32, 183usize, 1usize),
                    (1879048178u32, 184usize, 0usize),
                    (0u32, 184usize, 2usize),
                    (805306362u32, 186usize, 0usize),
                    (0u32, 186usize, 1usize),
                    (1879048178u32, 187usize, 0usize),
                    (0u32, 187usize, 1usize),
                    (1879048178u32, 188usize, 0usize),
                    (0u32, 188usize, 1usize),
                    (1879048178u32, 189usize, 0usize),
                    (0u32, 189usize, 2usize),
                    (1879048178u32, 191usize, 0usize),
                    (0u32, 191usize, 1usize),
                    (1879048178u32, 192usize, 0usize),
                    (0u32, 192usize, 1usize),
                    (1879048178u32, 193usize, 0usize),
                    (0u32, 193usize, 1usize),
                    (1879048178u32, 194usize, 0usize),
                    (0u32, 194usize, 2usize),
                    (1879048178u32, 196usize, 0usize),
                    (0u32, 196usize, 1usize),
                    (1879048178u32, 197usize, 0usize),
                    (0u32, 197usize, 3usize),
                    (0u32, 200usize, 3usize),
                    (0u32, 203usize, 1usize),
                    (1073741816u32, 204usize, 0usize),
                    (0u32, 204usize, 4usize),
                    (0u32, 208usize, 4usize),
                    (0u32, 212usize, 1usize),
                    (1073741816u32, 213usize, 0usize),
                    (0u32, 213usize, 3usize),
                    (0u32, 216usize, 3usize),
                    (0u32, 219usize, 1usize),
                    (1073741816u32, 220usize, 0usize),
                    (0u32, 220usize, 4usize),
                    (0u32, 224usize, 4usize),
                    (0u32, 228usize, 1usize),
                    (1073741816u32, 229usize, 0usize),
                    (0u32, 229usize, 1usize),
                    (0u32, 230usize, 3usize),
                    (0u32, 233usize, 1usize),
                    (1073741816u32, 234usize, 0usize),
                    (0u32, 234usize, 1usize),
                    (0u32, 235usize, 4usize),
                    (0u32, 239usize, 1usize),
                    (1073741816u32, 240usize, 0usize),
                    (0u32, 240usize, 1usize),
                    (0u32, 241usize, 3usize),
                    (0u32, 244usize, 1usize),
                    (1073741816u32, 245usize, 0usize),
                    (0u32, 245usize, 1usize),
                    (0u32, 246usize, 3usize),
                    (0u32, 249usize, 1usize),
                    (1073741816u32, 250usize, 0usize),
                    (0u32, 250usize, 1usize),
                    (268435454u32, 251usize, 0usize),
                    (0u32, 251usize, 1usize),
                    (1879048178u32, 252usize, 0usize),
                    (0u32, 252usize, 2usize),
                    (268435454u32, 254usize, 0usize),
                    (0u32, 254usize, 1usize),
                    (1879048178u32, 255usize, 0usize),
                    (0u32, 255usize, 1usize),
                    (268435454u32, 256usize, 0usize),
                    (0u32, 256usize, 1usize),
                    (1879048178u32, 257usize, 0usize),
                    (0u32, 257usize, 2usize),
                    (268435454u32, 259usize, 0usize),
                    (0u32, 259usize, 1usize),
                    (1879048178u32, 260usize, 0usize),
                    (0u32, 260usize, 1usize),
                    (1879048178u32, 261usize, 0usize),
                    (0u32, 261usize, 1usize),
                    (1879048178u32, 262usize, 0usize),
                    (0u32, 262usize, 2usize),
                    (1879048178u32, 264usize, 0usize),
                    (0u32, 264usize, 1usize),
                    (1879048178u32, 265usize, 0usize),
                    (0u32, 265usize, 1usize),
                    (1879048178u32, 266usize, 0usize),
                    (0u32, 266usize, 1usize),
                    (1879048178u32, 267usize, 0usize),
                    (0u32, 267usize, 2usize),
                    (1879048178u32, 269usize, 0usize),
                    (0u32, 269usize, 1usize),
                    (1879048178u32, 270usize, 0usize),
                    (0u32, 270usize, 1usize),
                    (805306362u32, 271usize, 0usize),
                    (0u32, 271usize, 1usize),
                    (1879048178u32, 272usize, 0usize),
                    (0u32, 272usize, 2usize),
                    (805306362u32, 274usize, 0usize),
                    (0u32, 274usize, 1usize),
                    (1879048178u32, 275usize, 0usize),
                    (0u32, 275usize, 1usize),
                    (805306362u32, 276usize, 0usize),
                    (0u32, 276usize, 1usize),
                    (1879048178u32, 277usize, 0usize),
                    (0u32, 277usize, 2usize),
                    (805306362u32, 279usize, 0usize),
                    (0u32, 279usize, 1usize),
                    (1879048178u32, 280usize, 0usize),
                    (0u32, 280usize, 3usize),
                    (0u32, 283usize, 3usize),
                    (0u32, 286usize, 1usize),
                    (1073741816u32, 287usize, 0usize),
                    (0u32, 287usize, 4usize),
                    (0u32, 291usize, 4usize),
                    (0u32, 295usize, 1usize),
                    (1073741816u32, 296usize, 0usize),
                    (0u32, 296usize, 3usize),
                    (0u32, 299usize, 3usize),
                    (0u32, 302usize, 1usize),
                    (1073741816u32, 303usize, 0usize),
                    (0u32, 303usize, 4usize),
                    (0u32, 307usize, 4usize),
                    (0u32, 311usize, 1usize),
                    (1073741816u32, 312usize, 0usize),
                    (0u32, 312usize, 1usize),
                    (0u32, 313usize, 4usize),
                    (0u32, 317usize, 1usize),
                    (1073741816u32, 318usize, 0usize),
                    (0u32, 318usize, 1usize),
                    (0u32, 319usize, 3usize),
                    (0u32, 322usize, 1usize),
                    (1073741816u32, 323usize, 0usize),
                    (0u32, 323usize, 1usize),
                    (0u32, 324usize, 3usize),
                    (0u32, 327usize, 1usize),
                    (1073741816u32, 328usize, 0usize),
                    (0u32, 328usize, 1usize),
                    (0u32, 329usize, 0usize),
                    (0u32, 329usize, 1usize),
                    (1073741816u32, 330usize, 0usize),
                    (0u32, 330usize, 1usize),
                    (1879048178u32, 331usize, 0usize),
                    (0u32, 331usize, 1usize),
                    (1879048178u32, 332usize, 0usize),
                    (0u32, 332usize, 1usize),
                    (1879048178u32, 333usize, 0usize),
                    (0u32, 333usize, 1usize),
                    (1879048178u32, 334usize, 0usize),
                    (0u32, 334usize, 1usize),
                    (1879047922u32, 335usize, 0usize),
                    (0u32, 335usize, 1usize),
                    (1879048178u32, 336usize, 0usize),
                    (0u32, 336usize, 2usize),
                    (1879047922u32, 338usize, 0usize),
                    (0u32, 338usize, 1usize),
                    (1879048178u32, 339usize, 0usize),
                    (0u32, 339usize, 1usize),
                    (1879047922u32, 340usize, 0usize),
                    (0u32, 340usize, 1usize),
                    (1879048178u32, 341usize, 0usize),
                    (0u32, 341usize, 2usize),
                    (1879047922u32, 343usize, 0usize),
                    (0u32, 343usize, 1usize),
                    (1879048178u32, 344usize, 0usize),
                    (0u32, 344usize, 1usize),
                    (805306362u32, 345usize, 0usize),
                    (0u32, 345usize, 1usize),
                    (1879048178u32, 346usize, 0usize),
                    (0u32, 346usize, 2usize),
                    (805306362u32, 348usize, 0usize),
                    (0u32, 348usize, 1usize),
                    (1879048178u32, 349usize, 0usize),
                    (0u32, 349usize, 1usize),
                    (805306362u32, 350usize, 0usize),
                    (0u32, 350usize, 1usize),
                    (1879048178u32, 351usize, 0usize),
                    (0u32, 351usize, 2usize),
                    (805306362u32, 353usize, 0usize),
                    (0u32, 353usize, 1usize),
                    (1879048178u32, 354usize, 0usize),
                    (0u32, 354usize, 1usize),
                    (1879048178u32, 355usize, 0usize),
                    (0u32, 355usize, 1usize),
                    (1879048178u32, 356usize, 0usize),
                    (0u32, 356usize, 2usize),
                    (1879048178u32, 358usize, 0usize),
                    (0u32, 358usize, 1usize),
                    (1879048178u32, 359usize, 0usize),
                    (0u32, 359usize, 1usize),
                    (1879048178u32, 360usize, 0usize),
                    (0u32, 360usize, 1usize),
                    (1879048178u32, 361usize, 0usize),
                    (0u32, 361usize, 2usize),
                    (1879048178u32, 363usize, 0usize),
                    (0u32, 363usize, 1usize),
                    (1879048178u32, 364usize, 0usize),
                    (0u32, 364usize, 3usize),
                    (0u32, 367usize, 3usize),
                    (0u32, 370usize, 1usize),
                    (1073741816u32, 371usize, 0usize),
                    (0u32, 371usize, 4usize),
                    (0u32, 375usize, 4usize),
                    (0u32, 379usize, 1usize),
                    (1073741816u32, 380usize, 0usize),
                    (0u32, 380usize, 3usize),
                    (0u32, 383usize, 3usize),
                    (0u32, 386usize, 1usize),
                    (1073741816u32, 387usize, 0usize),
                    (0u32, 387usize, 4usize),
                    (0u32, 391usize, 4usize),
                    (0u32, 395usize, 1usize),
                    (1073741816u32, 396usize, 0usize),
                    (0u32, 396usize, 1usize),
                    (0u32, 397usize, 3usize),
                    (0u32, 400usize, 1usize),
                    (1073741816u32, 401usize, 0usize),
                    (0u32, 401usize, 1usize),
                    (0u32, 402usize, 4usize),
                    (0u32, 406usize, 1usize),
                    (1073741816u32, 407usize, 0usize),
                    (0u32, 407usize, 1usize),
                    (0u32, 408usize, 3usize),
                    (0u32, 411usize, 1usize),
                    (1073741816u32, 412usize, 0usize),
                    (0u32, 412usize, 1usize),
                    (0u32, 413usize, 3usize),
                    (0u32, 416usize, 1usize),
                    (1073741816u32, 417usize, 0usize),
                    (0u32, 417usize, 1usize),
                    (268435454u32, 418usize, 0usize),
                    (0u32, 418usize, 1usize),
                    (1879048178u32, 419usize, 0usize),
                    (0u32, 419usize, 2usize),
                    (268435454u32, 421usize, 0usize),
                    (0u32, 421usize, 1usize),
                    (1879048178u32, 422usize, 0usize),
                    (0u32, 422usize, 1usize),
                    (268435454u32, 423usize, 0usize),
                    (0u32, 423usize, 1usize),
                    (1879048178u32, 424usize, 0usize),
                    (0u32, 424usize, 2usize),
                    (268435454u32, 426usize, 0usize),
                    (0u32, 426usize, 1usize),
                    (1879048178u32, 427usize, 0usize),
                    (0u32, 427usize, 1usize),
                    (1879048178u32, 428usize, 0usize),
                    (0u32, 428usize, 1usize),
                    (1879048178u32, 429usize, 0usize),
                    (0u32, 429usize, 2usize),
                    (1879048178u32, 431usize, 0usize),
                    (0u32, 431usize, 1usize),
                    (1879048178u32, 432usize, 0usize),
                    (0u32, 432usize, 1usize),
                    (1879048178u32, 433usize, 0usize),
                    (0u32, 433usize, 1usize),
                    (1879048178u32, 434usize, 0usize),
                    (0u32, 434usize, 2usize),
                    (1879048178u32, 436usize, 0usize),
                    (0u32, 436usize, 1usize),
                    (1879048178u32, 437usize, 0usize),
                    (0u32, 437usize, 1usize),
                    (805306362u32, 438usize, 0usize),
                    (0u32, 438usize, 1usize),
                    (1879048178u32, 439usize, 0usize),
                    (0u32, 439usize, 2usize),
                    (805306362u32, 441usize, 0usize),
                    (0u32, 441usize, 1usize),
                    (1879048178u32, 442usize, 0usize),
                    (0u32, 442usize, 1usize),
                    (805306362u32, 443usize, 0usize),
                    (0u32, 443usize, 1usize),
                    (1879048178u32, 444usize, 0usize),
                    (0u32, 444usize, 2usize),
                    (805306362u32, 446usize, 0usize),
                    (0u32, 446usize, 1usize),
                    (1879048178u32, 447usize, 0usize),
                    (0u32, 447usize, 3usize),
                    (0u32, 450usize, 3usize),
                    (0u32, 453usize, 1usize),
                    (1073741816u32, 454usize, 0usize),
                    (0u32, 454usize, 4usize),
                    (0u32, 458usize, 4usize),
                    (0u32, 462usize, 1usize),
                    (1073741816u32, 463usize, 0usize),
                    (0u32, 463usize, 3usize),
                    (0u32, 466usize, 3usize),
                    (0u32, 469usize, 1usize),
                    (1073741816u32, 470usize, 0usize),
                    (0u32, 470usize, 4usize),
                    (0u32, 474usize, 4usize),
                    (0u32, 478usize, 1usize),
                    (1073741816u32, 479usize, 0usize),
                    (0u32, 479usize, 1usize),
                    (0u32, 480usize, 4usize),
                    (0u32, 484usize, 1usize),
                    (1073741816u32, 485usize, 0usize),
                    (0u32, 485usize, 1usize),
                    (0u32, 486usize, 3usize),
                    (0u32, 489usize, 1usize),
                    (1073741816u32, 490usize, 0usize),
                    (0u32, 490usize, 1usize),
                    (0u32, 491usize, 3usize),
                    (0u32, 494usize, 1usize),
                    (1073741816u32, 495usize, 0usize),
                    (0u32, 495usize, 1usize),
                    (0u32, 496usize, 0usize),
                    (0u32, 496usize, 1usize),
                    (1073741816u32, 497usize, 0usize),
                    (0u32, 497usize, 1usize),
                    (1879048178u32, 498usize, 0usize),
                    (0u32, 498usize, 1usize),
                    (1879048178u32, 499usize, 0usize),
                    (0u32, 499usize, 1usize),
                    (1879048178u32, 500usize, 0usize),
                    (0u32, 500usize, 1usize),
                    (1879048178u32, 501usize, 0usize),
                    (0u32, 501usize, 1usize),
                    (1879047922u32, 502usize, 0usize),
                    (0u32, 502usize, 1usize),
                    (1879048178u32, 503usize, 0usize),
                    (0u32, 503usize, 2usize),
                    (1879047922u32, 505usize, 0usize),
                    (0u32, 505usize, 1usize),
                    (1879048178u32, 506usize, 0usize),
                    (0u32, 506usize, 1usize),
                    (1879047922u32, 507usize, 0usize),
                    (0u32, 507usize, 1usize),
                    (1879048178u32, 508usize, 0usize),
                    (0u32, 508usize, 2usize),
                    (1879047922u32, 510usize, 0usize),
                    (0u32, 510usize, 1usize),
                    (1879048178u32, 511usize, 0usize),
                    (0u32, 511usize, 1usize),
                    (805306362u32, 512usize, 0usize),
                    (0u32, 512usize, 1usize),
                    (1879048178u32, 513usize, 0usize),
                    (0u32, 513usize, 2usize),
                    (805306362u32, 515usize, 0usize),
                    (0u32, 515usize, 1usize),
                    (1879048178u32, 516usize, 0usize),
                    (0u32, 516usize, 1usize),
                    (805306362u32, 517usize, 0usize),
                    (0u32, 517usize, 1usize),
                    (1879048178u32, 518usize, 0usize),
                    (0u32, 518usize, 2usize),
                    (805306362u32, 520usize, 0usize),
                    (0u32, 520usize, 1usize),
                    (1879048178u32, 521usize, 0usize),
                    (0u32, 521usize, 1usize),
                    (1879048178u32, 522usize, 0usize),
                    (0u32, 522usize, 1usize),
                    (1879048178u32, 523usize, 0usize),
                    (0u32, 523usize, 2usize),
                    (1879048178u32, 525usize, 0usize),
                    (0u32, 525usize, 1usize),
                    (1879048178u32, 526usize, 0usize),
                    (0u32, 526usize, 1usize),
                    (1879048178u32, 527usize, 0usize),
                    (0u32, 527usize, 1usize),
                    (1879048178u32, 528usize, 0usize),
                    (0u32, 528usize, 2usize),
                    (1879048178u32, 530usize, 0usize),
                    (0u32, 530usize, 1usize),
                    (1879048178u32, 531usize, 0usize),
                    (0u32, 531usize, 3usize),
                    (0u32, 534usize, 3usize),
                    (0u32, 537usize, 1usize),
                    (1073741816u32, 538usize, 0usize),
                    (0u32, 538usize, 4usize),
                    (0u32, 542usize, 4usize),
                    (0u32, 546usize, 1usize),
                    (1073741816u32, 547usize, 0usize),
                    (0u32, 547usize, 3usize),
                    (0u32, 550usize, 3usize),
                    (0u32, 553usize, 1usize),
                    (1073741816u32, 554usize, 0usize),
                    (0u32, 554usize, 4usize),
                    (0u32, 558usize, 4usize),
                    (0u32, 562usize, 1usize),
                    (1073741816u32, 563usize, 0usize),
                    (0u32, 563usize, 1usize),
                    (0u32, 564usize, 3usize),
                    (0u32, 567usize, 1usize),
                    (1073741816u32, 568usize, 0usize),
                    (0u32, 568usize, 1usize),
                    (0u32, 569usize, 4usize),
                    (0u32, 573usize, 1usize),
                    (1073741816u32, 574usize, 0usize),
                    (0u32, 574usize, 1usize),
                    (0u32, 575usize, 3usize),
                    (0u32, 578usize, 1usize),
                    (1073741816u32, 579usize, 0usize),
                    (0u32, 579usize, 1usize),
                    (0u32, 580usize, 3usize),
                    (0u32, 583usize, 1usize),
                    (1073741816u32, 584usize, 0usize),
                    (0u32, 584usize, 1usize),
                    (268435454u32, 585usize, 0usize),
                    (0u32, 585usize, 1usize),
                    (1879048178u32, 586usize, 0usize),
                    (0u32, 586usize, 2usize),
                    (268435454u32, 588usize, 0usize),
                    (0u32, 588usize, 1usize),
                    (1879048178u32, 589usize, 0usize),
                    (0u32, 589usize, 1usize),
                    (268435454u32, 590usize, 0usize),
                    (0u32, 590usize, 1usize),
                    (1879048178u32, 591usize, 0usize),
                    (0u32, 591usize, 2usize),
                    (268435454u32, 593usize, 0usize),
                    (0u32, 593usize, 1usize),
                    (1879048178u32, 594usize, 0usize),
                    (0u32, 594usize, 1usize),
                    (1879048178u32, 595usize, 0usize),
                    (0u32, 595usize, 1usize),
                    (1879048178u32, 596usize, 0usize),
                    (0u32, 596usize, 2usize),
                    (1879048178u32, 598usize, 0usize),
                    (0u32, 598usize, 1usize),
                    (1879048178u32, 599usize, 0usize),
                    (0u32, 599usize, 1usize),
                    (1879048178u32, 600usize, 0usize),
                    (0u32, 600usize, 1usize),
                    (1879048178u32, 601usize, 0usize),
                    (0u32, 601usize, 2usize),
                    (1879048178u32, 603usize, 0usize),
                    (0u32, 603usize, 1usize),
                    (1879048178u32, 604usize, 0usize),
                    (0u32, 604usize, 1usize),
                    (805306362u32, 605usize, 0usize),
                    (0u32, 605usize, 1usize),
                    (1879048178u32, 606usize, 0usize),
                    (0u32, 606usize, 2usize),
                    (805306362u32, 608usize, 0usize),
                    (0u32, 608usize, 1usize),
                    (1879048178u32, 609usize, 0usize),
                    (0u32, 609usize, 1usize),
                    (805306362u32, 610usize, 0usize),
                    (0u32, 610usize, 1usize),
                    (1879048178u32, 611usize, 0usize),
                    (0u32, 611usize, 2usize),
                    (805306362u32, 613usize, 0usize),
                    (0u32, 613usize, 1usize),
                    (1879048178u32, 614usize, 0usize),
                    (0u32, 614usize, 3usize),
                    (0u32, 617usize, 3usize),
                    (0u32, 620usize, 1usize),
                    (1073741816u32, 621usize, 0usize),
                    (0u32, 621usize, 4usize),
                    (0u32, 625usize, 4usize),
                    (0u32, 629usize, 1usize),
                    (1073741816u32, 630usize, 0usize),
                    (0u32, 630usize, 3usize),
                    (0u32, 633usize, 3usize),
                    (0u32, 636usize, 1usize),
                    (1073741816u32, 637usize, 0usize),
                    (0u32, 637usize, 4usize),
                    (0u32, 641usize, 4usize),
                    (0u32, 645usize, 1usize),
                    (1073741816u32, 646usize, 0usize),
                    (0u32, 646usize, 1usize),
                    (0u32, 647usize, 4usize),
                    (0u32, 651usize, 1usize),
                    (1073741816u32, 652usize, 0usize),
                    (0u32, 652usize, 1usize),
                    (0u32, 653usize, 3usize),
                    (0u32, 656usize, 1usize),
                    (1073741816u32, 657usize, 0usize),
                    (0u32, 657usize, 1usize),
                    (0u32, 658usize, 3usize),
                    (0u32, 661usize, 1usize),
                    (1073741816u32, 662usize, 0usize),
                    (0u32, 662usize, 1usize),
                    (0u32, 663usize, 0usize),
                    (0u32, 663usize, 1usize),
                    (1073741816u32, 664usize, 0usize),
                    (0u32, 664usize, 1usize),
                    (1879048178u32, 665usize, 0usize),
                    (0u32, 665usize, 1usize),
                    (1879048178u32, 666usize, 0usize),
                    (0u32, 666usize, 1usize),
                    (1879048178u32, 667usize, 0usize),
                    (0u32, 667usize, 1usize),
                    (1879048178u32, 668usize, 0usize),
                    (0u32, 668usize, 1usize),
                    (805306362u32, 669usize, 0usize),
                    (0u32, 669usize, 1usize),
                    (1879048178u32, 670usize, 0usize),
                    (0u32, 670usize, 2usize),
                    (805306362u32, 672usize, 0usize),
                    (0u32, 672usize, 1usize),
                    (1879048178u32, 673usize, 0usize),
                    (0u32, 673usize, 1usize),
                    (805306362u32, 674usize, 0usize),
                    (0u32, 674usize, 1usize),
                    (1879048178u32, 675usize, 0usize),
                    (0u32, 675usize, 2usize),
                    (805306362u32, 677usize, 0usize),
                    (0u32, 677usize, 1usize),
                    (1879048178u32, 678usize, 0usize),
                    (0u32, 678usize, 1usize),
                    (268435390u32, 679usize, 0usize),
                    (0u32, 679usize, 1usize),
                    (1879048178u32, 680usize, 0usize),
                    (0u32, 680usize, 2usize),
                    (268435390u32, 682usize, 0usize),
                    (0u32, 682usize, 1usize),
                    (1879048178u32, 683usize, 0usize),
                    (0u32, 683usize, 1usize),
                    (268435390u32, 684usize, 0usize),
                    (0u32, 684usize, 1usize),
                    (1879048178u32, 685usize, 0usize),
                    (0u32, 685usize, 2usize),
                    (268435390u32, 687usize, 0usize),
                    (0u32, 687usize, 1usize),
                    (1879048178u32, 688usize, 0usize),
                    (0u32, 688usize, 1usize),
                    (805306234u32, 689usize, 0usize),
                    (0u32, 689usize, 1usize),
                    (1879048178u32, 690usize, 0usize),
                    (0u32, 690usize, 2usize),
                    (805306234u32, 692usize, 0usize),
                    (0u32, 692usize, 1usize),
                    (1879048178u32, 693usize, 0usize),
                    (0u32, 693usize, 1usize),
                    (805306234u32, 694usize, 0usize),
                    (0u32, 694usize, 1usize),
                    (1879048178u32, 695usize, 0usize),
                    (0u32, 695usize, 2usize),
                    (805306234u32, 697usize, 0usize),
                    (0u32, 697usize, 1usize),
                    (1879048178u32, 698usize, 0usize),
                    (0u32, 698usize, 3usize),
                    (0u32, 701usize, 4usize),
                    (0u32, 705usize, 1usize),
                    (1073741816u32, 706usize, 0usize),
                    (0u32, 706usize, 4usize),
                    (0u32, 710usize, 3usize),
                    (0u32, 713usize, 1usize),
                    (1073741816u32, 714usize, 0usize),
                    (0u32, 714usize, 3usize),
                    (0u32, 717usize, 4usize),
                    (0u32, 721usize, 1usize),
                    (1073741816u32, 722usize, 0usize),
                    (0u32, 722usize, 4usize),
                    (0u32, 726usize, 3usize),
                    (0u32, 729usize, 1usize),
                    (1073741816u32, 730usize, 0usize),
                    (0u32, 730usize, 1usize),
                    (0u32, 731usize, 3usize),
                    (0u32, 734usize, 1usize),
                    (1073741816u32, 735usize, 0usize),
                    (0u32, 735usize, 1usize),
                    (0u32, 736usize, 4usize),
                    (0u32, 740usize, 1usize),
                    (1073741816u32, 741usize, 0usize),
                    (0u32, 741usize, 1usize),
                    (0u32, 742usize, 3usize),
                    (0u32, 745usize, 1usize),
                    (1073741816u32, 746usize, 0usize),
                    (0u32, 746usize, 1usize),
                    (0u32, 747usize, 4usize),
                    (0u32, 751usize, 1usize),
                    (1073741816u32, 752usize, 0usize),
                    (0u32, 752usize, 1usize),
                    (805306234u32, 753usize, 0usize),
                    (0u32, 753usize, 1usize),
                    (1879048178u32, 754usize, 0usize),
                    (0u32, 754usize, 2usize),
                    (805306234u32, 756usize, 0usize),
                    (0u32, 756usize, 1usize),
                    (1879048178u32, 757usize, 0usize),
                    (0u32, 757usize, 1usize),
                    (805306234u32, 758usize, 0usize),
                    (0u32, 758usize, 1usize),
                    (1879048178u32, 759usize, 0usize),
                    (0u32, 759usize, 2usize),
                    (805306234u32, 761usize, 0usize),
                    (0u32, 761usize, 1usize),
                    (1879048178u32, 762usize, 0usize),
                    (0u32, 762usize, 1usize),
                    (1879048178u32, 763usize, 0usize),
                    (0u32, 763usize, 1usize),
                    (1879048178u32, 764usize, 0usize),
                    (0u32, 764usize, 2usize),
                    (1879048178u32, 766usize, 0usize),
                    (0u32, 766usize, 1usize),
                    (1879048178u32, 767usize, 0usize),
                    (0u32, 767usize, 1usize),
                    (1879048178u32, 768usize, 0usize),
                    (0u32, 768usize, 1usize),
                    (1879048178u32, 769usize, 0usize),
                    (0u32, 769usize, 2usize),
                    (1879048178u32, 771usize, 0usize),
                    (0u32, 771usize, 1usize),
                    (1879048178u32, 772usize, 0usize),
                    (0u32, 772usize, 1usize),
                    (268435454u32, 773usize, 0usize),
                    (0u32, 773usize, 1usize),
                    (1879048178u32, 774usize, 0usize),
                    (0u32, 774usize, 2usize),
                    (268435454u32, 776usize, 0usize),
                    (0u32, 776usize, 1usize),
                    (1879048178u32, 777usize, 0usize),
                    (0u32, 777usize, 1usize),
                    (268435454u32, 778usize, 0usize),
                    (0u32, 778usize, 1usize),
                    (1879048178u32, 779usize, 0usize),
                    (0u32, 779usize, 2usize),
                    (268435454u32, 781usize, 0usize),
                    (0u32, 781usize, 1usize),
                    (1879048178u32, 782usize, 0usize),
                    (0u32, 782usize, 3usize),
                    (0u32, 785usize, 4usize),
                    (0u32, 789usize, 1usize),
                    (1073741816u32, 790usize, 0usize),
                    (0u32, 790usize, 4usize),
                    (0u32, 794usize, 3usize),
                    (0u32, 797usize, 1usize),
                    (1073741816u32, 798usize, 0usize),
                    (0u32, 798usize, 3usize),
                    (0u32, 801usize, 4usize),
                    (0u32, 805usize, 1usize),
                    (1073741816u32, 806usize, 0usize),
                    (0u32, 806usize, 4usize),
                    (0u32, 810usize, 3usize),
                    (0u32, 813usize, 1usize),
                    (1073741816u32, 814usize, 0usize),
                    (0u32, 814usize, 1usize),
                    (0u32, 815usize, 4usize),
                    (0u32, 819usize, 1usize),
                    (1073741816u32, 820usize, 0usize),
                    (0u32, 820usize, 1usize),
                    (0u32, 821usize, 3usize),
                    (0u32, 824usize, 1usize),
                    (1073741816u32, 825usize, 0usize),
                    (0u32, 825usize, 1usize),
                    (0u32, 826usize, 4usize),
                    (0u32, 830usize, 1usize),
                    (1073741816u32, 831usize, 0usize),
                    (0u32, 831usize, 1usize),
                    (0u32, 832usize, 3usize),
                    (0u32, 835usize, 1usize),
                    (1073741816u32, 836usize, 0usize),
                    (0u32, 836usize, 1usize),
                    (0u32, 837usize, 1usize),
                    (0u32, 838usize, 1usize),
                    (1879048178u32, 839usize, 0usize),
                    (0u32, 839usize, 2usize),
                    (0u32, 841usize, 2usize),
                    (0u32, 843usize, 1usize),
                    (1879048178u32, 844usize, 0usize),
                    (0u32, 844usize, 1usize),
                    (0u32, 845usize, 1usize),
                    (0u32, 846usize, 1usize),
                    (1879048178u32, 847usize, 0usize),
                    (0u32, 847usize, 2usize),
                    (0u32, 849usize, 2usize),
                    (0u32, 851usize, 1usize),
                    (1879048178u32, 852usize, 0usize),
                    (0u32, 852usize, 1usize),
                    (0u32, 853usize, 1usize),
                    (0u32, 854usize, 1usize),
                    (1879048178u32, 855usize, 0usize),
                    (0u32, 855usize, 2usize),
                    (0u32, 857usize, 2usize),
                    (0u32, 859usize, 1usize),
                    (1879048178u32, 860usize, 0usize),
                    (0u32, 860usize, 1usize),
                    (0u32, 861usize, 1usize),
                    (0u32, 862usize, 1usize),
                    (1879048178u32, 863usize, 0usize),
                    (0u32, 863usize, 2usize),
                    (0u32, 865usize, 2usize),
                    (0u32, 867usize, 1usize),
                    (1879048178u32, 868usize, 0usize),
                    (0u32, 868usize, 1usize),
                    (0u32, 869usize, 1usize),
                    (0u32, 870usize, 1usize),
                    (1879048178u32, 871usize, 0usize),
                    (0u32, 871usize, 2usize),
                    (0u32, 873usize, 2usize),
                    (0u32, 875usize, 1usize),
                    (1879048178u32, 876usize, 0usize),
                    (0u32, 876usize, 1usize),
                    (0u32, 877usize, 1usize),
                    (0u32, 878usize, 1usize),
                    (1879048178u32, 879usize, 0usize),
                    (0u32, 879usize, 2usize),
                    (0u32, 881usize, 2usize),
                    (0u32, 883usize, 1usize),
                    (1879048178u32, 884usize, 0usize),
                    (0u32, 884usize, 1usize),
                    (0u32, 885usize, 3usize),
                    (0u32, 888usize, 1usize),
                    (1879048178u32, 889usize, 0usize),
                    (0u32, 889usize, 2usize),
                    (0u32, 891usize, 5usize),
                    (0u32, 896usize, 1usize),
                    (1879048178u32, 897usize, 0usize),
                    (0u32, 897usize, 1usize),
                    (0u32, 898usize, 3usize),
                    (0u32, 901usize, 1usize),
                    (1879048178u32, 902usize, 0usize),
                    (0u32, 902usize, 2usize),
                    (0u32, 904usize, 5usize),
                    (0u32, 909usize, 1usize),
                    (1879048178u32, 910usize, 0usize),
                    (0u32, 910usize, 1usize),
                    (1879048178u32, 911usize, 0usize),
                    (0u32, 911usize, 1usize),
                    (1879048178u32, 912usize, 0usize),
                    (0u32, 912usize, 1usize),
                    (1879048178u32, 913usize, 0usize),
                    (0u32, 913usize, 1usize),
                    (1879048178u32, 914usize, 0usize),
                    (0u32, 914usize, 1usize),
                    (1879048178u32, 915usize, 0usize),
                    (0u32, 915usize, 1usize),
                    (1879048178u32, 916usize, 0usize),
                    (0u32, 916usize, 1usize),
                    (1879048178u32, 917usize, 0usize),
                    (0u32, 917usize, 1usize),
                    (1879048178u32, 918usize, 0usize),
                    (0u32, 918usize, 1usize),
                    (1879048178u32, 919usize, 0usize),
                    (0u32, 919usize, 1usize),
                    (1879048178u32, 920usize, 0usize),
                    (0u32, 920usize, 1usize),
                    (1879048178u32, 921usize, 0usize),
                    (0u32, 921usize, 1usize),
                    (1879048178u32, 922usize, 0usize),
                    (0u32, 922usize, 1usize),
                    (805306362u32, 923usize, 0usize),
                    (0u32, 923usize, 1usize),
                    (1879048178u32, 924usize, 0usize),
                    (0u32, 924usize, 2usize),
                    (805306362u32, 926usize, 0usize),
                    (0u32, 926usize, 1usize),
                    (1879048178u32, 927usize, 0usize),
                    (0u32, 927usize, 1usize),
                    (805306362u32, 928usize, 0usize),
                    (0u32, 928usize, 1usize),
                    (1879048178u32, 929usize, 0usize),
                    (0u32, 929usize, 2usize),
                    (805306362u32, 931usize, 0usize),
                    (0u32, 931usize, 1usize),
                    (1879048178u32, 932usize, 0usize),
                    (0u32, 932usize, 1usize),
                    (268435390u32, 933usize, 0usize),
                    (0u32, 933usize, 1usize),
                    (1879048178u32, 934usize, 0usize),
                    (0u32, 934usize, 2usize),
                    (268435390u32, 936usize, 0usize),
                    (0u32, 936usize, 1usize),
                    (1879048178u32, 937usize, 0usize),
                    (0u32, 937usize, 1usize),
                    (268435390u32, 938usize, 0usize),
                    (0u32, 938usize, 1usize),
                    (1879048178u32, 939usize, 0usize),
                    (0u32, 939usize, 2usize),
                    (268435390u32, 941usize, 0usize),
                    (0u32, 941usize, 1usize),
                    (1879048178u32, 942usize, 0usize),
                    (0u32, 942usize, 1usize),
                    (805306234u32, 943usize, 0usize),
                    (0u32, 943usize, 1usize),
                    (1879048178u32, 944usize, 0usize),
                    (0u32, 944usize, 2usize),
                    (805306234u32, 946usize, 0usize),
                    (0u32, 946usize, 1usize),
                    (1879048178u32, 947usize, 0usize),
                    (0u32, 947usize, 1usize),
                    (805306234u32, 948usize, 0usize),
                    (0u32, 948usize, 1usize),
                    (1879048178u32, 949usize, 0usize),
                    (0u32, 949usize, 2usize),
                    (805306234u32, 951usize, 0usize),
                    (0u32, 951usize, 1usize),
                    (1879048178u32, 952usize, 0usize),
                    (0u32, 952usize, 3usize),
                    (0u32, 955usize, 4usize),
                    (0u32, 959usize, 1usize),
                    (1073741816u32, 960usize, 0usize),
                    (0u32, 960usize, 4usize),
                    (0u32, 964usize, 3usize),
                    (0u32, 967usize, 1usize),
                    (1073741816u32, 968usize, 0usize),
                    (0u32, 968usize, 3usize),
                    (0u32, 971usize, 4usize),
                    (0u32, 975usize, 1usize),
                    (1073741816u32, 976usize, 0usize),
                    (0u32, 976usize, 4usize),
                    (0u32, 980usize, 3usize),
                    (0u32, 983usize, 1usize),
                    (1073741816u32, 984usize, 0usize),
                    (0u32, 984usize, 1usize),
                    (0u32, 985usize, 3usize),
                    (0u32, 988usize, 1usize),
                    (1073741816u32, 989usize, 0usize),
                    (0u32, 989usize, 1usize),
                    (0u32, 990usize, 4usize),
                    (0u32, 994usize, 1usize),
                    (1073741816u32, 995usize, 0usize),
                    (0u32, 995usize, 1usize),
                    (0u32, 996usize, 3usize),
                    (0u32, 999usize, 1usize),
                    (1073741816u32, 1000usize, 0usize),
                    (0u32, 1000usize, 1usize),
                    (0u32, 1001usize, 4usize),
                    (0u32, 1005usize, 1usize),
                    (1073741816u32, 1006usize, 0usize),
                    (0u32, 1006usize, 1usize),
                    (805306234u32, 1007usize, 0usize),
                    (0u32, 1007usize, 1usize),
                    (1879048178u32, 1008usize, 0usize),
                    (0u32, 1008usize, 2usize),
                    (805306234u32, 1010usize, 0usize),
                    (0u32, 1010usize, 1usize),
                    (1879048178u32, 1011usize, 0usize),
                    (0u32, 1011usize, 1usize),
                    (805306234u32, 1012usize, 0usize),
                    (0u32, 1012usize, 1usize),
                    (1879048178u32, 1013usize, 0usize),
                    (0u32, 1013usize, 2usize),
                    (805306234u32, 1015usize, 0usize),
                    (0u32, 1015usize, 1usize),
                    (1879048178u32, 1016usize, 0usize),
                    (0u32, 1016usize, 1usize),
                    (1879048178u32, 1017usize, 0usize),
                    (0u32, 1017usize, 1usize),
                    (1879048178u32, 1018usize, 0usize),
                    (0u32, 1018usize, 2usize),
                    (1879048178u32, 1020usize, 0usize),
                    (0u32, 1020usize, 1usize),
                    (1879048178u32, 1021usize, 0usize),
                    (0u32, 1021usize, 1usize),
                    (1879048178u32, 1022usize, 0usize),
                    (0u32, 1022usize, 1usize),
                    (1879048178u32, 1023usize, 0usize),
                    (0u32, 1023usize, 2usize),
                    (1879048178u32, 1025usize, 0usize),
                    (0u32, 1025usize, 1usize),
                    (1879048178u32, 1026usize, 0usize),
                    (0u32, 1026usize, 1usize),
                    (268435454u32, 1027usize, 0usize),
                    (0u32, 1027usize, 1usize),
                    (1879048178u32, 1028usize, 0usize),
                    (0u32, 1028usize, 2usize),
                    (268435454u32, 1030usize, 0usize),
                    (0u32, 1030usize, 1usize),
                    (1879048178u32, 1031usize, 0usize),
                    (0u32, 1031usize, 1usize),
                    (268435454u32, 1032usize, 0usize),
                    (0u32, 1032usize, 1usize),
                    (1879048178u32, 1033usize, 0usize),
                    (0u32, 1033usize, 2usize),
                    (268435454u32, 1035usize, 0usize),
                    (0u32, 1035usize, 1usize),
                    (1879048178u32, 1036usize, 0usize),
                    (0u32, 1036usize, 3usize),
                    (0u32, 1039usize, 4usize),
                    (0u32, 1043usize, 1usize),
                    (1073741816u32, 1044usize, 0usize),
                    (0u32, 1044usize, 4usize),
                    (0u32, 1048usize, 3usize),
                    (0u32, 1051usize, 1usize),
                    (1073741816u32, 1052usize, 0usize),
                    (0u32, 1052usize, 3usize),
                    (0u32, 1055usize, 4usize),
                    (0u32, 1059usize, 1usize),
                    (1073741816u32, 1060usize, 0usize),
                    (0u32, 1060usize, 4usize),
                    (0u32, 1064usize, 3usize),
                    (0u32, 1067usize, 1usize),
                    (1073741816u32, 1068usize, 0usize),
                    (0u32, 1068usize, 1usize),
                    (0u32, 1069usize, 4usize),
                    (0u32, 1073usize, 1usize),
                    (1073741816u32, 1074usize, 0usize),
                    (0u32, 1074usize, 1usize),
                    (0u32, 1075usize, 3usize),
                    (0u32, 1078usize, 1usize),
                    (1073741816u32, 1079usize, 0usize),
                    (0u32, 1079usize, 1usize),
                    (0u32, 1080usize, 4usize),
                    (0u32, 1084usize, 1usize),
                    (1073741816u32, 1085usize, 0usize),
                    (0u32, 1085usize, 1usize),
                    (0u32, 1086usize, 3usize),
                    (0u32, 1089usize, 1usize),
                    (1073741816u32, 1090usize, 0usize),
                    (0u32, 1090usize, 1usize),
                    (0u32, 1091usize, 1usize),
                    (0u32, 1092usize, 1usize),
                    (1879048178u32, 1093usize, 0usize),
                    (0u32, 1093usize, 2usize),
                    (0u32, 1095usize, 2usize),
                    (0u32, 1097usize, 1usize),
                    (1879048178u32, 1098usize, 0usize),
                    (0u32, 1098usize, 1usize),
                    (0u32, 1099usize, 1usize),
                    (0u32, 1100usize, 1usize),
                    (1879048178u32, 1101usize, 0usize),
                    (0u32, 1101usize, 2usize),
                    (0u32, 1103usize, 2usize),
                    (0u32, 1105usize, 1usize),
                    (1879048178u32, 1106usize, 0usize),
                    (0u32, 1106usize, 1usize),
                    (0u32, 1107usize, 1usize),
                    (0u32, 1108usize, 1usize),
                    (1879048178u32, 1109usize, 0usize),
                    (0u32, 1109usize, 2usize),
                    (0u32, 1111usize, 2usize),
                    (0u32, 1113usize, 1usize),
                    (1879048178u32, 1114usize, 0usize),
                    (0u32, 1114usize, 1usize),
                    (0u32, 1115usize, 1usize),
                    (0u32, 1116usize, 1usize),
                    (1879048178u32, 1117usize, 0usize),
                    (0u32, 1117usize, 2usize),
                    (0u32, 1119usize, 2usize),
                    (0u32, 1121usize, 1usize),
                    (1879048178u32, 1122usize, 0usize),
                    (0u32, 1122usize, 1usize),
                    (0u32, 1123usize, 1usize),
                    (0u32, 1124usize, 1usize),
                    (1879048178u32, 1125usize, 0usize),
                    (0u32, 1125usize, 2usize),
                    (0u32, 1127usize, 2usize),
                    (0u32, 1129usize, 1usize),
                    (1879048178u32, 1130usize, 0usize),
                    (0u32, 1130usize, 1usize),
                    (0u32, 1131usize, 1usize),
                    (0u32, 1132usize, 1usize),
                    (1879048178u32, 1133usize, 0usize),
                    (0u32, 1133usize, 2usize),
                    (0u32, 1135usize, 2usize),
                    (0u32, 1137usize, 1usize),
                    (1879048178u32, 1138usize, 0usize),
                    (0u32, 1138usize, 1usize),
                    (0u32, 1139usize, 3usize),
                    (0u32, 1142usize, 1usize),
                    (1879048178u32, 1143usize, 0usize),
                    (0u32, 1143usize, 2usize),
                    (0u32, 1145usize, 5usize),
                    (0u32, 1150usize, 1usize),
                    (1879048178u32, 1151usize, 0usize),
                    (0u32, 1151usize, 1usize),
                    (0u32, 1152usize, 3usize),
                    (0u32, 1155usize, 1usize),
                    (1879048178u32, 1156usize, 0usize),
                    (0u32, 1156usize, 2usize),
                    (0u32, 1158usize, 5usize),
                    (0u32, 1163usize, 1usize),
                    (1879048178u32, 1164usize, 0usize),
                    (0u32, 1164usize, 1usize),
                    (1879048178u32, 1165usize, 0usize),
                    (0u32, 1165usize, 1usize),
                    (1879048178u32, 1166usize, 0usize),
                    (0u32, 1166usize, 1usize),
                    (1879048178u32, 1167usize, 0usize),
                    (0u32, 1167usize, 1usize),
                    (1879048178u32, 1168usize, 0usize),
                    (0u32, 1168usize, 1usize),
                    (1879048178u32, 1169usize, 0usize),
                    (0u32, 1169usize, 1usize),
                    (1879048178u32, 1170usize, 0usize),
                    (0u32, 1170usize, 1usize),
                    (1879048178u32, 1171usize, 0usize),
                    (0u32, 1171usize, 1usize),
                    (1879048178u32, 1172usize, 0usize),
                    (0u32, 1172usize, 1usize),
                    (1879048178u32, 1173usize, 0usize),
                    (0u32, 1173usize, 1usize),
                    (1879048178u32, 1174usize, 0usize),
                    (0u32, 1174usize, 1usize),
                    (1879048178u32, 1175usize, 0usize),
                    (0u32, 1175usize, 1usize),
                    (1879048178u32, 1176usize, 0usize),
                    (0u32, 1176usize, 1usize),
                    (805306362u32, 1177usize, 0usize),
                    (0u32, 1177usize, 1usize),
                    (1879048178u32, 1178usize, 0usize),
                    (0u32, 1178usize, 2usize),
                    (805306362u32, 1180usize, 0usize),
                    (0u32, 1180usize, 1usize),
                    (1879048178u32, 1181usize, 0usize),
                    (0u32, 1181usize, 1usize),
                    (805306362u32, 1182usize, 0usize),
                    (0u32, 1182usize, 1usize),
                    (1879048178u32, 1183usize, 0usize),
                    (0u32, 1183usize, 2usize),
                    (805306362u32, 1185usize, 0usize),
                    (0u32, 1185usize, 1usize),
                    (1879048178u32, 1186usize, 0usize),
                    (0u32, 1186usize, 1usize),
                    (268435390u32, 1187usize, 0usize),
                    (0u32, 1187usize, 1usize),
                    (1879048178u32, 1188usize, 0usize),
                    (0u32, 1188usize, 2usize),
                    (268435390u32, 1190usize, 0usize),
                    (0u32, 1190usize, 1usize),
                    (1879048178u32, 1191usize, 0usize),
                    (0u32, 1191usize, 1usize),
                    (268435390u32, 1192usize, 0usize),
                    (0u32, 1192usize, 1usize),
                    (1879048178u32, 1193usize, 0usize),
                    (0u32, 1193usize, 2usize),
                    (268435390u32, 1195usize, 0usize),
                    (0u32, 1195usize, 1usize),
                    (1879048178u32, 1196usize, 0usize),
                    (0u32, 1196usize, 1usize),
                    (805306234u32, 1197usize, 0usize),
                    (0u32, 1197usize, 1usize),
                    (1879048178u32, 1198usize, 0usize),
                    (0u32, 1198usize, 2usize),
                    (805306234u32, 1200usize, 0usize),
                    (0u32, 1200usize, 1usize),
                    (1879048178u32, 1201usize, 0usize),
                    (0u32, 1201usize, 1usize),
                    (805306234u32, 1202usize, 0usize),
                    (0u32, 1202usize, 1usize),
                    (1879048178u32, 1203usize, 0usize),
                    (0u32, 1203usize, 2usize),
                    (805306234u32, 1205usize, 0usize),
                    (0u32, 1205usize, 1usize),
                    (1879048178u32, 1206usize, 0usize),
                    (0u32, 1206usize, 3usize),
                    (0u32, 1209usize, 4usize),
                    (0u32, 1213usize, 1usize),
                    (1073741816u32, 1214usize, 0usize),
                    (0u32, 1214usize, 4usize),
                    (0u32, 1218usize, 3usize),
                    (0u32, 1221usize, 1usize),
                    (1073741816u32, 1222usize, 0usize),
                    (0u32, 1222usize, 3usize),
                    (0u32, 1225usize, 4usize),
                    (0u32, 1229usize, 1usize),
                    (1073741816u32, 1230usize, 0usize),
                    (0u32, 1230usize, 4usize),
                    (0u32, 1234usize, 3usize),
                    (0u32, 1237usize, 1usize),
                    (1073741816u32, 1238usize, 0usize),
                    (0u32, 1238usize, 1usize),
                    (0u32, 1239usize, 3usize),
                    (0u32, 1242usize, 1usize),
                    (1073741816u32, 1243usize, 0usize),
                    (0u32, 1243usize, 1usize),
                    (0u32, 1244usize, 4usize),
                    (0u32, 1248usize, 1usize),
                    (1073741816u32, 1249usize, 0usize),
                    (0u32, 1249usize, 1usize),
                    (0u32, 1250usize, 3usize),
                    (0u32, 1253usize, 1usize),
                    (1073741816u32, 1254usize, 0usize),
                    (0u32, 1254usize, 1usize),
                    (0u32, 1255usize, 4usize),
                    (0u32, 1259usize, 1usize),
                    (1073741816u32, 1260usize, 0usize),
                    (0u32, 1260usize, 1usize),
                    (805306234u32, 1261usize, 0usize),
                    (0u32, 1261usize, 1usize),
                    (1879048178u32, 1262usize, 0usize),
                    (0u32, 1262usize, 2usize),
                    (805306234u32, 1264usize, 0usize),
                    (0u32, 1264usize, 1usize),
                    (1879048178u32, 1265usize, 0usize),
                    (0u32, 1265usize, 1usize),
                    (805306234u32, 1266usize, 0usize),
                    (0u32, 1266usize, 1usize),
                    (1879048178u32, 1267usize, 0usize),
                    (0u32, 1267usize, 2usize),
                    (805306234u32, 1269usize, 0usize),
                    (0u32, 1269usize, 1usize),
                    (1879048178u32, 1270usize, 0usize),
                    (0u32, 1270usize, 1usize),
                    (1879048178u32, 1271usize, 0usize),
                    (0u32, 1271usize, 1usize),
                    (1879048178u32, 1272usize, 0usize),
                    (0u32, 1272usize, 2usize),
                    (1879048178u32, 1274usize, 0usize),
                    (0u32, 1274usize, 1usize),
                    (1879048178u32, 1275usize, 0usize),
                    (0u32, 1275usize, 1usize),
                    (1879048178u32, 1276usize, 0usize),
                    (0u32, 1276usize, 1usize),
                    (1879048178u32, 1277usize, 0usize),
                    (0u32, 1277usize, 2usize),
                    (1879048178u32, 1279usize, 0usize),
                    (0u32, 1279usize, 1usize),
                    (1879048178u32, 1280usize, 0usize),
                    (0u32, 1280usize, 1usize),
                    (268435454u32, 1281usize, 0usize),
                    (0u32, 1281usize, 1usize),
                    (1879048178u32, 1282usize, 0usize),
                    (0u32, 1282usize, 2usize),
                    (268435454u32, 1284usize, 0usize),
                    (0u32, 1284usize, 1usize),
                    (1879048178u32, 1285usize, 0usize),
                    (0u32, 1285usize, 1usize),
                    (268435454u32, 1286usize, 0usize),
                    (0u32, 1286usize, 1usize),
                    (1879048178u32, 1287usize, 0usize),
                    (0u32, 1287usize, 2usize),
                    (268435454u32, 1289usize, 0usize),
                    (0u32, 1289usize, 1usize),
                    (1879048178u32, 1290usize, 0usize),
                    (0u32, 1290usize, 3usize),
                    (0u32, 1293usize, 4usize),
                    (0u32, 1297usize, 1usize),
                    (1073741816u32, 1298usize, 0usize),
                    (0u32, 1298usize, 4usize),
                    (0u32, 1302usize, 3usize),
                    (0u32, 1305usize, 1usize),
                    (1073741816u32, 1306usize, 0usize),
                    (0u32, 1306usize, 3usize),
                    (0u32, 1309usize, 4usize),
                    (0u32, 1313usize, 1usize),
                    (1073741816u32, 1314usize, 0usize),
                    (0u32, 1314usize, 4usize),
                    (0u32, 1318usize, 3usize),
                    (0u32, 1321usize, 1usize),
                    (1073741816u32, 1322usize, 0usize),
                    (0u32, 1322usize, 1usize),
                    (0u32, 1323usize, 4usize),
                    (0u32, 1327usize, 1usize),
                    (1073741816u32, 1328usize, 0usize),
                    (0u32, 1328usize, 1usize),
                    (0u32, 1329usize, 3usize),
                    (0u32, 1332usize, 1usize),
                    (1073741816u32, 1333usize, 0usize),
                    (0u32, 1333usize, 1usize),
                    (0u32, 1334usize, 4usize),
                    (0u32, 1338usize, 1usize),
                    (1073741816u32, 1339usize, 0usize),
                    (0u32, 1339usize, 1usize),
                    (0u32, 1340usize, 3usize),
                    (0u32, 1343usize, 1usize),
                    (1073741816u32, 1344usize, 0usize),
                    (0u32, 1344usize, 1usize),
                    (0u32, 1345usize, 1usize),
                    (0u32, 1346usize, 1usize),
                    (1879048178u32, 1347usize, 0usize),
                    (0u32, 1347usize, 2usize),
                    (0u32, 1349usize, 2usize),
                    (0u32, 1351usize, 1usize),
                    (1879048178u32, 1352usize, 0usize),
                    (0u32, 1352usize, 1usize),
                    (0u32, 1353usize, 1usize),
                    (0u32, 1354usize, 1usize),
                    (1879048178u32, 1355usize, 0usize),
                    (0u32, 1355usize, 2usize),
                    (0u32, 1357usize, 2usize),
                    (0u32, 1359usize, 1usize),
                    (1879048178u32, 1360usize, 0usize),
                    (0u32, 1360usize, 1usize),
                    (0u32, 1361usize, 1usize),
                    (0u32, 1362usize, 1usize),
                    (1879048178u32, 1363usize, 0usize),
                    (0u32, 1363usize, 2usize),
                    (0u32, 1365usize, 2usize),
                    (0u32, 1367usize, 1usize),
                    (1879048178u32, 1368usize, 0usize),
                    (0u32, 1368usize, 1usize),
                    (0u32, 1369usize, 1usize),
                    (0u32, 1370usize, 1usize),
                    (1879048178u32, 1371usize, 0usize),
                    (0u32, 1371usize, 2usize),
                    (0u32, 1373usize, 2usize),
                    (0u32, 1375usize, 1usize),
                    (1879048178u32, 1376usize, 0usize),
                    (0u32, 1376usize, 1usize),
                    (0u32, 1377usize, 1usize),
                    (0u32, 1378usize, 1usize),
                    (1879048178u32, 1379usize, 0usize),
                    (0u32, 1379usize, 2usize),
                    (0u32, 1381usize, 2usize),
                    (0u32, 1383usize, 1usize),
                    (1879048178u32, 1384usize, 0usize),
                    (0u32, 1384usize, 1usize),
                    (0u32, 1385usize, 1usize),
                    (0u32, 1386usize, 1usize),
                    (1879048178u32, 1387usize, 0usize),
                    (0u32, 1387usize, 2usize),
                    (0u32, 1389usize, 2usize),
                    (0u32, 1391usize, 1usize),
                    (1879048178u32, 1392usize, 0usize),
                    (0u32, 1392usize, 1usize),
                    (0u32, 1393usize, 3usize),
                    (0u32, 1396usize, 1usize),
                    (1879048178u32, 1397usize, 0usize),
                    (0u32, 1397usize, 2usize),
                    (0u32, 1399usize, 5usize),
                    (0u32, 1404usize, 1usize),
                    (1879048178u32, 1405usize, 0usize),
                    (0u32, 1405usize, 1usize),
                    (0u32, 1406usize, 3usize),
                    (0u32, 1409usize, 1usize),
                    (1879048178u32, 1410usize, 0usize),
                    (0u32, 1410usize, 2usize),
                    (0u32, 1412usize, 5usize),
                    (0u32, 1417usize, 1usize),
                    (1879048178u32, 1418usize, 0usize),
                    (0u32, 1418usize, 1usize),
                    (1879048178u32, 1419usize, 0usize),
                    (0u32, 1419usize, 1usize),
                    (1879048178u32, 1420usize, 0usize),
                    (0u32, 1420usize, 1usize),
                    (1879048178u32, 1421usize, 0usize),
                    (0u32, 1421usize, 1usize),
                    (1879048178u32, 1422usize, 0usize),
                    (0u32, 1422usize, 1usize),
                    (1879048178u32, 1423usize, 0usize),
                    (0u32, 1423usize, 1usize),
                    (1879048178u32, 1424usize, 0usize),
                    (0u32, 1424usize, 1usize),
                    (1879048178u32, 1425usize, 0usize),
                    (0u32, 1425usize, 1usize),
                    (1879048178u32, 1426usize, 0usize),
                    (0u32, 1426usize, 1usize),
                    (1879048178u32, 1427usize, 0usize),
                    (0u32, 1427usize, 1usize),
                    (1879048178u32, 1428usize, 0usize),
                    (0u32, 1428usize, 1usize),
                    (1879048178u32, 1429usize, 0usize),
                    (0u32, 1429usize, 1usize),
                    (1879048178u32, 1430usize, 0usize),
                    (0u32, 1430usize, 1usize),
                    (805306362u32, 1431usize, 0usize),
                    (0u32, 1431usize, 1usize),
                    (1879048178u32, 1432usize, 0usize),
                    (0u32, 1432usize, 2usize),
                    (805306362u32, 1434usize, 0usize),
                    (0u32, 1434usize, 1usize),
                    (1879048178u32, 1435usize, 0usize),
                    (0u32, 1435usize, 1usize),
                    (805306362u32, 1436usize, 0usize),
                    (0u32, 1436usize, 1usize),
                    (1879048178u32, 1437usize, 0usize),
                    (0u32, 1437usize, 2usize),
                    (805306362u32, 1439usize, 0usize),
                    (0u32, 1439usize, 1usize),
                    (1879048178u32, 1440usize, 0usize),
                    (0u32, 1440usize, 1usize),
                    (268435390u32, 1441usize, 0usize),
                    (0u32, 1441usize, 1usize),
                    (1879048178u32, 1442usize, 0usize),
                    (0u32, 1442usize, 2usize),
                    (268435390u32, 1444usize, 0usize),
                    (0u32, 1444usize, 1usize),
                    (1879048178u32, 1445usize, 0usize),
                    (0u32, 1445usize, 1usize),
                    (268435390u32, 1446usize, 0usize),
                    (0u32, 1446usize, 1usize),
                    (1879048178u32, 1447usize, 0usize),
                    (0u32, 1447usize, 2usize),
                    (268435390u32, 1449usize, 0usize),
                    (0u32, 1449usize, 1usize),
                    (1879048178u32, 1450usize, 0usize),
                    (0u32, 1450usize, 1usize),
                    (805306234u32, 1451usize, 0usize),
                    (0u32, 1451usize, 1usize),
                    (1879048178u32, 1452usize, 0usize),
                    (0u32, 1452usize, 2usize),
                    (805306234u32, 1454usize, 0usize),
                    (0u32, 1454usize, 1usize),
                    (1879048178u32, 1455usize, 0usize),
                    (0u32, 1455usize, 1usize),
                    (805306234u32, 1456usize, 0usize),
                    (0u32, 1456usize, 1usize),
                    (1879048178u32, 1457usize, 0usize),
                    (0u32, 1457usize, 2usize),
                    (805306234u32, 1459usize, 0usize),
                    (0u32, 1459usize, 1usize),
                    (1879048178u32, 1460usize, 0usize),
                    (0u32, 1460usize, 3usize),
                    (0u32, 1463usize, 4usize),
                    (0u32, 1467usize, 1usize),
                    (1073741816u32, 1468usize, 0usize),
                    (0u32, 1468usize, 4usize),
                    (0u32, 1472usize, 3usize),
                    (0u32, 1475usize, 1usize),
                    (1073741816u32, 1476usize, 0usize),
                    (0u32, 1476usize, 3usize),
                    (0u32, 1479usize, 4usize),
                    (0u32, 1483usize, 1usize),
                    (1073741816u32, 1484usize, 0usize),
                    (0u32, 1484usize, 4usize),
                    (0u32, 1488usize, 3usize),
                    (0u32, 1491usize, 1usize),
                    (1073741816u32, 1492usize, 0usize),
                    (0u32, 1492usize, 1usize),
                    (0u32, 1493usize, 3usize),
                    (0u32, 1496usize, 1usize),
                    (1073741816u32, 1497usize, 0usize),
                    (0u32, 1497usize, 1usize),
                    (0u32, 1498usize, 4usize),
                    (0u32, 1502usize, 1usize),
                    (1073741816u32, 1503usize, 0usize),
                    (0u32, 1503usize, 1usize),
                    (0u32, 1504usize, 3usize),
                    (0u32, 1507usize, 1usize),
                    (1073741816u32, 1508usize, 0usize),
                    (0u32, 1508usize, 1usize),
                    (0u32, 1509usize, 4usize),
                    (0u32, 1513usize, 1usize),
                    (1073741816u32, 1514usize, 0usize),
                    (0u32, 1514usize, 1usize),
                    (805306234u32, 1515usize, 0usize),
                    (0u32, 1515usize, 1usize),
                    (1879048178u32, 1516usize, 0usize),
                    (0u32, 1516usize, 2usize),
                    (805306234u32, 1518usize, 0usize),
                    (0u32, 1518usize, 1usize),
                    (1879048178u32, 1519usize, 0usize),
                    (0u32, 1519usize, 1usize),
                    (805306234u32, 1520usize, 0usize),
                    (0u32, 1520usize, 1usize),
                    (1879048178u32, 1521usize, 0usize),
                    (0u32, 1521usize, 2usize),
                    (805306234u32, 1523usize, 0usize),
                    (0u32, 1523usize, 1usize),
                    (1879048178u32, 1524usize, 0usize),
                    (0u32, 1524usize, 1usize),
                    (1879048178u32, 1525usize, 0usize),
                    (0u32, 1525usize, 1usize),
                    (1879048178u32, 1526usize, 0usize),
                    (0u32, 1526usize, 2usize),
                    (1879048178u32, 1528usize, 0usize),
                    (0u32, 1528usize, 1usize),
                    (1879048178u32, 1529usize, 0usize),
                    (0u32, 1529usize, 1usize),
                    (1879048178u32, 1530usize, 0usize),
                    (0u32, 1530usize, 1usize),
                    (1879048178u32, 1531usize, 0usize),
                    (0u32, 1531usize, 2usize),
                    (1879048178u32, 1533usize, 0usize),
                    (0u32, 1533usize, 1usize),
                    (1879048178u32, 1534usize, 0usize),
                    (0u32, 1534usize, 1usize),
                    (268435454u32, 1535usize, 0usize),
                    (0u32, 1535usize, 1usize),
                    (1879048178u32, 1536usize, 0usize),
                    (0u32, 1536usize, 2usize),
                    (268435454u32, 1538usize, 0usize),
                    (0u32, 1538usize, 1usize),
                    (1879048178u32, 1539usize, 0usize),
                    (0u32, 1539usize, 1usize),
                    (268435454u32, 1540usize, 0usize),
                    (0u32, 1540usize, 1usize),
                    (1879048178u32, 1541usize, 0usize),
                    (0u32, 1541usize, 2usize),
                    (268435454u32, 1543usize, 0usize),
                    (0u32, 1543usize, 1usize),
                    (1879048178u32, 1544usize, 0usize),
                    (0u32, 1544usize, 3usize),
                    (0u32, 1547usize, 4usize),
                    (0u32, 1551usize, 1usize),
                    (1073741816u32, 1552usize, 0usize),
                    (0u32, 1552usize, 4usize),
                    (0u32, 1556usize, 3usize),
                    (0u32, 1559usize, 1usize),
                    (1073741816u32, 1560usize, 0usize),
                    (0u32, 1560usize, 3usize),
                    (0u32, 1563usize, 4usize),
                    (0u32, 1567usize, 1usize),
                    (1073741816u32, 1568usize, 0usize),
                    (0u32, 1568usize, 4usize),
                    (0u32, 1572usize, 3usize),
                    (0u32, 1575usize, 1usize),
                    (1073741816u32, 1576usize, 0usize),
                    (0u32, 1576usize, 1usize),
                    (0u32, 1577usize, 4usize),
                    (0u32, 1581usize, 1usize),
                    (1073741816u32, 1582usize, 0usize),
                    (0u32, 1582usize, 1usize),
                    (0u32, 1583usize, 3usize),
                    (0u32, 1586usize, 1usize),
                    (1073741816u32, 1587usize, 0usize),
                    (0u32, 1587usize, 1usize),
                    (0u32, 1588usize, 4usize),
                    (0u32, 1592usize, 1usize),
                    (1073741816u32, 1593usize, 0usize),
                    (0u32, 1593usize, 1usize),
                    (0u32, 1594usize, 3usize),
                    (0u32, 1597usize, 1usize),
                    (1073741816u32, 1598usize, 0usize),
                    (0u32, 1598usize, 1usize),
                    (0u32, 1599usize, 1usize),
                    (0u32, 1600usize, 1usize),
                    (1879048178u32, 1601usize, 0usize),
                    (0u32, 1601usize, 2usize),
                    (0u32, 1603usize, 2usize),
                    (0u32, 1605usize, 1usize),
                    (1879048178u32, 1606usize, 0usize),
                    (0u32, 1606usize, 1usize),
                    (0u32, 1607usize, 1usize),
                    (0u32, 1608usize, 1usize),
                    (1879048178u32, 1609usize, 0usize),
                    (0u32, 1609usize, 2usize),
                    (0u32, 1611usize, 2usize),
                    (0u32, 1613usize, 1usize),
                    (1879048178u32, 1614usize, 0usize),
                    (0u32, 1614usize, 1usize),
                    (0u32, 1615usize, 1usize),
                    (0u32, 1616usize, 1usize),
                    (1879048178u32, 1617usize, 0usize),
                    (0u32, 1617usize, 2usize),
                    (0u32, 1619usize, 2usize),
                    (0u32, 1621usize, 1usize),
                    (1879048178u32, 1622usize, 0usize),
                    (0u32, 1622usize, 1usize),
                    (0u32, 1623usize, 1usize),
                    (0u32, 1624usize, 1usize),
                    (1879048178u32, 1625usize, 0usize),
                    (0u32, 1625usize, 2usize),
                    (0u32, 1627usize, 2usize),
                    (0u32, 1629usize, 1usize),
                    (1879048178u32, 1630usize, 0usize),
                    (0u32, 1630usize, 1usize),
                    (0u32, 1631usize, 1usize),
                    (0u32, 1632usize, 1usize),
                    (1879048178u32, 1633usize, 0usize),
                    (0u32, 1633usize, 2usize),
                    (0u32, 1635usize, 2usize),
                    (0u32, 1637usize, 1usize),
                    (1879048178u32, 1638usize, 0usize),
                    (0u32, 1638usize, 1usize),
                    (0u32, 1639usize, 1usize),
                    (0u32, 1640usize, 1usize),
                    (1879048178u32, 1641usize, 0usize),
                    (0u32, 1641usize, 2usize),
                    (0u32, 1643usize, 2usize),
                    (0u32, 1645usize, 1usize),
                    (1879048178u32, 1646usize, 0usize),
                    (0u32, 1646usize, 1usize),
                    (0u32, 1647usize, 3usize),
                    (0u32, 1650usize, 1usize),
                    (1879048178u32, 1651usize, 0usize),
                    (0u32, 1651usize, 2usize),
                    (0u32, 1653usize, 5usize),
                    (0u32, 1658usize, 1usize),
                    (1879048178u32, 1659usize, 0usize),
                    (0u32, 1659usize, 1usize),
                    (0u32, 1660usize, 3usize),
                    (0u32, 1663usize, 1usize),
                    (1879048178u32, 1664usize, 0usize),
                    (0u32, 1664usize, 2usize),
                    (0u32, 1666usize, 5usize),
                    (0u32, 1671usize, 1usize),
                    (1879048178u32, 1672usize, 0usize),
                    (0u32, 1672usize, 1usize),
                    (1879048178u32, 1673usize, 0usize),
                    (0u32, 1673usize, 1usize),
                    (1879048178u32, 1674usize, 0usize),
                    (0u32, 1674usize, 1usize),
                    (1879048178u32, 1675usize, 0usize),
                    (0u32, 1675usize, 1usize),
                    (1879048178u32, 1676usize, 0usize),
                    (0u32, 1676usize, 1usize),
                    (1879048178u32, 1677usize, 0usize),
                    (0u32, 1677usize, 1usize),
                    (1879048178u32, 1678usize, 0usize),
                    (0u32, 1678usize, 1usize),
                    (1879048178u32, 1679usize, 0usize),
                    (0u32, 1679usize, 1usize),
                    (1879048178u32, 1680usize, 0usize),
                    (0u32, 1680usize, 1usize),
                    (1879048178u32, 1681usize, 0usize),
                    (0u32, 1681usize, 1usize),
                    (1879048178u32, 1682usize, 0usize),
                ];
                #[allow(clippy::large_const_arrays)]
                const VL_TERMS: [(u32, usize); 1682usize] = [
                    (268435454u32, 212usize),
                    (268435454u32, 216usize),
                    (16777216u32, 64usize),
                    (1996488705u32, 212usize),
                    (268435454u32, 217usize),
                    (268435454u32, 213usize),
                    (268435454u32, 218usize),
                    (16777216u32, 65usize),
                    (1996488705u32, 213usize),
                    (268435454u32, 219usize),
                    (268435454u32, 212usize),
                    (268435454u32, 220usize),
                    (16777216u32, 64usize),
                    (1996488705u32, 212usize),
                    (268435454u32, 221usize),
                    (268435454u32, 213usize),
                    (268435454u32, 222usize),
                    (16777216u32, 65usize),
                    (1996488705u32, 213usize),
                    (268435454u32, 223usize),
                    (268435454u32, 212usize),
                    (268435454u32, 224usize),
                    (16777216u32, 64usize),
                    (1996488705u32, 212usize),
                    (268435454u32, 225usize),
                    (268435454u32, 213usize),
                    (268435454u32, 226usize),
                    (16777216u32, 65usize),
                    (1996488705u32, 213usize),
                    (268435454u32, 227usize),
                    (33554432u32, 212usize),
                    (1979711489u32, 216usize),
                    (536870908u32, 217usize),
                    (1073741824u32, 213usize),
                    (939524097u32, 222usize),
                    (1073741688u32, 223usize),
                    (268435454u32, 228usize),
                    (131072u32, 64usize),
                    (2013134849u32, 212usize),
                    (1979711489u32, 217usize),
                    (536870908u32, 218usize),
                    (4194304u32, 65usize),
                    (2009071617u32, 213usize),
                    (1073741688u32, 220usize),
                    (939524097u32, 223usize),
                    (268435454u32, 229usize),
                    (33554432u32, 213usize),
                    (1979711489u32, 218usize),
                    (536870908u32, 219usize),
                    (1073741824u32, 212usize),
                    (939524097u32, 220usize),
                    (1073741688u32, 221usize),
                    (268435454u32, 230usize),
                    (131072u32, 65usize),
                    (2013134849u32, 213usize),
                    (536870908u32, 216usize),
                    (1979711489u32, 219usize),
                    (4194304u32, 64usize),
                    (2009071617u32, 212usize),
                    (939524097u32, 221usize),
                    (1073741688u32, 222usize),
                    (268435454u32, 231usize),
                    (268435454u32, 228usize),
                    (536870912u32, 212usize),
                    (1476395009u32, 224usize),
                    (536870844u32, 225usize),
                    (268435454u32, 232usize),
                    (268435454u32, 229usize),
                    (2097152u32, 64usize),
                    (2011168769u32, 212usize),
                    (1476395009u32, 225usize),
                    (536870844u32, 226usize),
                    (268435454u32, 233usize),
                    (268435454u32, 230usize),
                    (536870912u32, 213usize),
                    (1476395009u32, 226usize),
                    (536870844u32, 227usize),
                    (268435454u32, 234usize),
                    (268435454u32, 231usize),
                    (2097152u32, 65usize),
                    (2011168769u32, 213usize),
                    (1476395009u32, 227usize),
                    (268435454u32, 235usize),
                    (268435454u32, 214usize),
                    (268435454u32, 238usize),
                    (16777216u32, 142usize),
                    (1996488705u32, 214usize),
                    (268435454u32, 239usize),
                    (268435454u32, 215usize),
                    (268435454u32, 240usize),
                    (16777216u32, 143usize),
                    (1996488705u32, 215usize),
                    (268435454u32, 241usize),
                    (268435454u32, 214usize),
                    (268435454u32, 242usize),
                    (16777216u32, 142usize),
                    (1996488705u32, 214usize),
                    (268435454u32, 243usize),
                    (268435454u32, 215usize),
                    (268435454u32, 244usize),
                    (16777216u32, 143usize),
                    (1996488705u32, 215usize),
                    (268435454u32, 245usize),
                    (268435454u32, 214usize),
                    (268435454u32, 246usize),
                    (16777216u32, 142usize),
                    (1996488705u32, 214usize),
                    (268435454u32, 247usize),
                    (268435454u32, 215usize),
                    (268435454u32, 248usize),
                    (16777216u32, 143usize),
                    (1996488705u32, 215usize),
                    (268435454u32, 249usize),
                    (134217727u32, 215usize),
                    (1879048194u32, 240usize),
                    (134217455u32, 241usize),
                    (536870912u32, 215usize),
                    (1476395009u32, 244usize),
                    (536870844u32, 245usize),
                    (268435454u32, 250usize),
                    (8388608u32, 143usize),
                    (2004877313u32, 215usize),
                    (134217455u32, 238usize),
                    (1879048194u32, 241usize),
                    (2097152u32, 143usize),
                    (2011168769u32, 215usize),
                    (536870844u32, 242usize),
                    (1476395009u32, 245usize),
                    (268435454u32, 251usize),
                    (134217727u32, 214usize),
                    (1879048194u32, 238usize),
                    (134217455u32, 239usize),
                    (536870912u32, 214usize),
                    (1476395009u32, 242usize),
                    (536870844u32, 243usize),
                    (268435454u32, 252usize),
                    (8388608u32, 142usize),
                    (2004877313u32, 214usize),
                    (1879048194u32, 239usize),
                    (134217455u32, 240usize),
                    (2097152u32, 142usize),
                    (2011168769u32, 214usize),
                    (1476395009u32, 243usize),
                    (536870844u32, 244usize),
                    (268435454u32, 253usize),
                    (268435454u32, 250usize),
                    (4194304u32, 142usize),
                    (2009071617u32, 214usize),
                    (939524097u32, 247usize),
                    (1073741688u32, 248usize),
                    (268435454u32, 254usize),
                    (268435454u32, 251usize),
                    (1073741824u32, 215usize),
                    (939524097u32, 248usize),
                    (1073741688u32, 249usize),
                    (268435454u32, 255usize),
                    (268435454u32, 252usize),
                    (4194304u32, 143usize),
                    (2009071617u32, 215usize),
                    (939524097u32, 249usize),
                    (268435454u32, 256usize),
                    (268435454u32, 253usize),
                    (268435454u32, 257usize),
                    (268435454u32, 262usize),
                    (268435454u32, 262usize),
                    (268435454u32, 263usize),
                    (268435454u32, 263usize),
                    (268435454u32, 264usize),
                    (268435454u32, 268usize),
                    (16777216u32, 70usize),
                    (1996488705u32, 264usize),
                    (268435454u32, 269usize),
                    (268435454u32, 265usize),
                    (268435454u32, 270usize),
                    (16777216u32, 71usize),
                    (1996488705u32, 265usize),
                    (268435454u32, 271usize),
                    (268435454u32, 264usize),
                    (268435454u32, 272usize),
                    (16777216u32, 70usize),
                    (1996488705u32, 264usize),
                    (268435454u32, 273usize),
                    (268435454u32, 265usize),
                    (268435454u32, 274usize),
                    (16777216u32, 71usize),
                    (1996488705u32, 265usize),
                    (268435454u32, 275usize),
                    (268435454u32, 264usize),
                    (268435454u32, 276usize),
                    (16777216u32, 70usize),
                    (1996488705u32, 264usize),
                    (268435454u32, 277usize),
                    (268435454u32, 265usize),
                    (268435454u32, 278usize),
                    (16777216u32, 71usize),
                    (1996488705u32, 265usize),
                    (268435454u32, 279usize),
                    (33554432u32, 264usize),
                    (1979711489u32, 268usize),
                    (536870908u32, 269usize),
                    (1073741824u32, 265usize),
                    (939524097u32, 274usize),
                    (1073741688u32, 275usize),
                    (268435454u32, 280usize),
                    (131072u32, 70usize),
                    (2013134849u32, 264usize),
                    (1979711489u32, 269usize),
                    (536870908u32, 270usize),
                    (4194304u32, 71usize),
                    (2009071617u32, 265usize),
                    (1073741688u32, 272usize),
                    (939524097u32, 275usize),
                    (268435454u32, 281usize),
                    (33554432u32, 265usize),
                    (1979711489u32, 270usize),
                    (536870908u32, 271usize),
                    (1073741824u32, 264usize),
                    (939524097u32, 272usize),
                    (1073741688u32, 273usize),
                    (268435454u32, 282usize),
                    (131072u32, 71usize),
                    (2013134849u32, 265usize),
                    (536870908u32, 268usize),
                    (1979711489u32, 271usize),
                    (4194304u32, 70usize),
                    (2009071617u32, 264usize),
                    (939524097u32, 273usize),
                    (1073741688u32, 274usize),
                    (268435454u32, 283usize),
                    (268435454u32, 280usize),
                    (536870912u32, 264usize),
                    (1476395009u32, 276usize),
                    (536870844u32, 277usize),
                    (268435454u32, 284usize),
                    (268435454u32, 281usize),
                    (2097152u32, 70usize),
                    (2011168769u32, 264usize),
                    (1476395009u32, 277usize),
                    (536870844u32, 278usize),
                    (268435454u32, 285usize),
                    (268435454u32, 282usize),
                    (536870912u32, 265usize),
                    (1476395009u32, 278usize),
                    (536870844u32, 279usize),
                    (268435454u32, 286usize),
                    (268435454u32, 283usize),
                    (2097152u32, 71usize),
                    (2011168769u32, 265usize),
                    (1476395009u32, 279usize),
                    (268435454u32, 287usize),
                    (268435454u32, 266usize),
                    (268435454u32, 290usize),
                    (16777216u32, 148usize),
                    (1996488705u32, 266usize),
                    (268435454u32, 291usize),
                    (268435454u32, 267usize),
                    (268435454u32, 292usize),
                    (16777216u32, 149usize),
                    (1996488705u32, 267usize),
                    (268435454u32, 293usize),
                    (268435454u32, 266usize),
                    (268435454u32, 294usize),
                    (16777216u32, 148usize),
                    (1996488705u32, 266usize),
                    (268435454u32, 295usize),
                    (268435454u32, 267usize),
                    (268435454u32, 296usize),
                    (16777216u32, 149usize),
                    (1996488705u32, 267usize),
                    (268435454u32, 297usize),
                    (268435454u32, 266usize),
                    (268435454u32, 298usize),
                    (16777216u32, 148usize),
                    (1996488705u32, 266usize),
                    (268435454u32, 299usize),
                    (268435454u32, 267usize),
                    (268435454u32, 300usize),
                    (16777216u32, 149usize),
                    (1996488705u32, 267usize),
                    (268435454u32, 301usize),
                    (134217727u32, 267usize),
                    (1879048194u32, 292usize),
                    (134217455u32, 293usize),
                    (536870912u32, 267usize),
                    (1476395009u32, 296usize),
                    (536870844u32, 297usize),
                    (268435454u32, 302usize),
                    (8388608u32, 149usize),
                    (2004877313u32, 267usize),
                    (134217455u32, 290usize),
                    (1879048194u32, 293usize),
                    (2097152u32, 149usize),
                    (2011168769u32, 267usize),
                    (536870844u32, 294usize),
                    (1476395009u32, 297usize),
                    (268435454u32, 303usize),
                    (134217727u32, 266usize),
                    (1879048194u32, 290usize),
                    (134217455u32, 291usize),
                    (536870912u32, 266usize),
                    (1476395009u32, 294usize),
                    (536870844u32, 295usize),
                    (268435454u32, 304usize),
                    (8388608u32, 148usize),
                    (2004877313u32, 266usize),
                    (1879048194u32, 291usize),
                    (134217455u32, 292usize),
                    (2097152u32, 148usize),
                    (2011168769u32, 266usize),
                    (1476395009u32, 295usize),
                    (536870844u32, 296usize),
                    (268435454u32, 305usize),
                    (268435454u32, 302usize),
                    (4194304u32, 148usize),
                    (2009071617u32, 266usize),
                    (939524097u32, 299usize),
                    (1073741688u32, 300usize),
                    (268435454u32, 306usize),
                    (268435454u32, 303usize),
                    (1073741824u32, 267usize),
                    (939524097u32, 300usize),
                    (1073741688u32, 301usize),
                    (268435454u32, 307usize),
                    (268435454u32, 304usize),
                    (4194304u32, 149usize),
                    (2009071617u32, 267usize),
                    (939524097u32, 301usize),
                    (268435454u32, 308usize),
                    (268435454u32, 305usize),
                    (268435454u32, 309usize),
                    (268435454u32, 314usize),
                    (268435454u32, 314usize),
                    (268435454u32, 315usize),
                    (268435454u32, 315usize),
                    (268435454u32, 316usize),
                    (268435454u32, 320usize),
                    (16777216u32, 76usize),
                    (1996488705u32, 316usize),
                    (268435454u32, 321usize),
                    (268435454u32, 317usize),
                    (268435454u32, 322usize),
                    (16777216u32, 77usize),
                    (1996488705u32, 317usize),
                    (268435454u32, 323usize),
                    (268435454u32, 316usize),
                    (268435454u32, 324usize),
                    (16777216u32, 76usize),
                    (1996488705u32, 316usize),
                    (268435454u32, 325usize),
                    (268435454u32, 317usize),
                    (268435454u32, 326usize),
                    (16777216u32, 77usize),
                    (1996488705u32, 317usize),
                    (268435454u32, 327usize),
                    (268435454u32, 316usize),
                    (268435454u32, 328usize),
                    (16777216u32, 76usize),
                    (1996488705u32, 316usize),
                    (268435454u32, 329usize),
                    (268435454u32, 317usize),
                    (268435454u32, 330usize),
                    (16777216u32, 77usize),
                    (1996488705u32, 317usize),
                    (268435454u32, 331usize),
                    (33554432u32, 316usize),
                    (1979711489u32, 320usize),
                    (536870908u32, 321usize),
                    (1073741824u32, 317usize),
                    (939524097u32, 326usize),
                    (1073741688u32, 327usize),
                    (268435454u32, 332usize),
                    (131072u32, 76usize),
                    (2013134849u32, 316usize),
                    (1979711489u32, 321usize),
                    (536870908u32, 322usize),
                    (4194304u32, 77usize),
                    (2009071617u32, 317usize),
                    (1073741688u32, 324usize),
                    (939524097u32, 327usize),
                    (268435454u32, 333usize),
                    (33554432u32, 317usize),
                    (1979711489u32, 322usize),
                    (536870908u32, 323usize),
                    (1073741824u32, 316usize),
                    (939524097u32, 324usize),
                    (1073741688u32, 325usize),
                    (268435454u32, 334usize),
                    (131072u32, 77usize),
                    (2013134849u32, 317usize),
                    (536870908u32, 320usize),
                    (1979711489u32, 323usize),
                    (4194304u32, 76usize),
                    (2009071617u32, 316usize),
                    (939524097u32, 325usize),
                    (1073741688u32, 326usize),
                    (268435454u32, 335usize),
                    (268435454u32, 332usize),
                    (536870912u32, 316usize),
                    (1476395009u32, 328usize),
                    (536870844u32, 329usize),
                    (268435454u32, 336usize),
                    (268435454u32, 333usize),
                    (2097152u32, 76usize),
                    (2011168769u32, 316usize),
                    (1476395009u32, 329usize),
                    (536870844u32, 330usize),
                    (268435454u32, 337usize),
                    (268435454u32, 334usize),
                    (536870912u32, 317usize),
                    (1476395009u32, 330usize),
                    (536870844u32, 331usize),
                    (268435454u32, 338usize),
                    (268435454u32, 335usize),
                    (2097152u32, 77usize),
                    (2011168769u32, 317usize),
                    (1476395009u32, 331usize),
                    (268435454u32, 339usize),
                    (268435454u32, 318usize),
                    (268435454u32, 342usize),
                    (16777216u32, 260usize),
                    (1996488705u32, 318usize),
                    (268435454u32, 343usize),
                    (268435454u32, 319usize),
                    (268435454u32, 344usize),
                    (16777216u32, 261usize),
                    (1996488705u32, 319usize),
                    (268435454u32, 345usize),
                    (268435454u32, 318usize),
                    (268435454u32, 346usize),
                    (16777216u32, 260usize),
                    (1996488705u32, 318usize),
                    (268435454u32, 347usize),
                    (268435454u32, 319usize),
                    (268435454u32, 348usize),
                    (16777216u32, 261usize),
                    (1996488705u32, 319usize),
                    (268435454u32, 349usize),
                    (268435454u32, 318usize),
                    (268435454u32, 350usize),
                    (16777216u32, 260usize),
                    (1996488705u32, 318usize),
                    (268435454u32, 351usize),
                    (268435454u32, 319usize),
                    (268435454u32, 352usize),
                    (16777216u32, 261usize),
                    (1996488705u32, 319usize),
                    (268435454u32, 353usize),
                    (134217727u32, 319usize),
                    (1879048194u32, 344usize),
                    (134217455u32, 345usize),
                    (536870912u32, 319usize),
                    (1476395009u32, 348usize),
                    (536870844u32, 349usize),
                    (268435454u32, 354usize),
                    (8388608u32, 261usize),
                    (2004877313u32, 319usize),
                    (134217455u32, 342usize),
                    (1879048194u32, 345usize),
                    (2097152u32, 261usize),
                    (2011168769u32, 319usize),
                    (536870844u32, 346usize),
                    (1476395009u32, 349usize),
                    (268435454u32, 355usize),
                    (134217727u32, 318usize),
                    (1879048194u32, 342usize),
                    (134217455u32, 343usize),
                    (536870912u32, 318usize),
                    (1476395009u32, 346usize),
                    (536870844u32, 347usize),
                    (268435454u32, 356usize),
                    (8388608u32, 260usize),
                    (2004877313u32, 318usize),
                    (1879048194u32, 343usize),
                    (134217455u32, 344usize),
                    (2097152u32, 260usize),
                    (2011168769u32, 318usize),
                    (1476395009u32, 347usize),
                    (536870844u32, 348usize),
                    (268435454u32, 357usize),
                    (268435454u32, 354usize),
                    (4194304u32, 260usize),
                    (2009071617u32, 318usize),
                    (939524097u32, 351usize),
                    (1073741688u32, 352usize),
                    (268435454u32, 358usize),
                    (268435454u32, 355usize),
                    (1073741824u32, 319usize),
                    (939524097u32, 352usize),
                    (1073741688u32, 353usize),
                    (268435454u32, 359usize),
                    (268435454u32, 356usize),
                    (4194304u32, 261usize),
                    (2009071617u32, 319usize),
                    (939524097u32, 353usize),
                    (268435454u32, 360usize),
                    (268435454u32, 357usize),
                    (268435454u32, 361usize),
                    (268435454u32, 366usize),
                    (268435454u32, 366usize),
                    (268435454u32, 367usize),
                    (268435454u32, 367usize),
                    (268435454u32, 368usize),
                    (268435454u32, 372usize),
                    (16777216u32, 82usize),
                    (1996488705u32, 368usize),
                    (268435454u32, 373usize),
                    (268435454u32, 369usize),
                    (268435454u32, 374usize),
                    (16777216u32, 83usize),
                    (1996488705u32, 369usize),
                    (268435454u32, 375usize),
                    (268435454u32, 368usize),
                    (268435454u32, 376usize),
                    (16777216u32, 82usize),
                    (1996488705u32, 368usize),
                    (268435454u32, 377usize),
                    (268435454u32, 369usize),
                    (268435454u32, 378usize),
                    (16777216u32, 83usize),
                    (1996488705u32, 369usize),
                    (268435454u32, 379usize),
                    (268435454u32, 368usize),
                    (268435454u32, 380usize),
                    (16777216u32, 82usize),
                    (1996488705u32, 368usize),
                    (268435454u32, 381usize),
                    (268435454u32, 369usize),
                    (268435454u32, 382usize),
                    (16777216u32, 83usize),
                    (1996488705u32, 369usize),
                    (268435454u32, 383usize),
                    (33554432u32, 368usize),
                    (1979711489u32, 372usize),
                    (536870908u32, 373usize),
                    (1073741824u32, 369usize),
                    (939524097u32, 378usize),
                    (1073741688u32, 379usize),
                    (268435454u32, 384usize),
                    (131072u32, 82usize),
                    (2013134849u32, 368usize),
                    (1979711489u32, 373usize),
                    (536870908u32, 374usize),
                    (4194304u32, 83usize),
                    (2009071617u32, 369usize),
                    (1073741688u32, 376usize),
                    (939524097u32, 379usize),
                    (268435454u32, 385usize),
                    (33554432u32, 369usize),
                    (1979711489u32, 374usize),
                    (536870908u32, 375usize),
                    (1073741824u32, 368usize),
                    (939524097u32, 376usize),
                    (1073741688u32, 377usize),
                    (268435454u32, 386usize),
                    (131072u32, 83usize),
                    (2013134849u32, 369usize),
                    (536870908u32, 372usize),
                    (1979711489u32, 375usize),
                    (4194304u32, 82usize),
                    (2009071617u32, 368usize),
                    (939524097u32, 377usize),
                    (1073741688u32, 378usize),
                    (268435454u32, 387usize),
                    (268435454u32, 384usize),
                    (536870912u32, 368usize),
                    (1476395009u32, 380usize),
                    (536870844u32, 381usize),
                    (268435454u32, 388usize),
                    (268435454u32, 385usize),
                    (2097152u32, 82usize),
                    (2011168769u32, 368usize),
                    (1476395009u32, 381usize),
                    (536870844u32, 382usize),
                    (268435454u32, 389usize),
                    (268435454u32, 386usize),
                    (536870912u32, 369usize),
                    (1476395009u32, 382usize),
                    (536870844u32, 383usize),
                    (268435454u32, 390usize),
                    (268435454u32, 387usize),
                    (2097152u32, 83usize),
                    (2011168769u32, 369usize),
                    (1476395009u32, 383usize),
                    (268435454u32, 391usize),
                    (268435454u32, 370usize),
                    (268435454u32, 394usize),
                    (16777216u32, 312usize),
                    (1996488705u32, 370usize),
                    (268435454u32, 395usize),
                    (268435454u32, 371usize),
                    (268435454u32, 396usize),
                    (16777216u32, 313usize),
                    (1996488705u32, 371usize),
                    (268435454u32, 397usize),
                    (268435454u32, 370usize),
                    (268435454u32, 398usize),
                    (16777216u32, 312usize),
                    (1996488705u32, 370usize),
                    (268435454u32, 399usize),
                    (268435454u32, 371usize),
                    (268435454u32, 400usize),
                    (16777216u32, 313usize),
                    (1996488705u32, 371usize),
                    (268435454u32, 401usize),
                    (268435454u32, 370usize),
                    (268435454u32, 402usize),
                    (16777216u32, 312usize),
                    (1996488705u32, 370usize),
                    (268435454u32, 403usize),
                    (268435454u32, 371usize),
                    (268435454u32, 404usize),
                    (16777216u32, 313usize),
                    (1996488705u32, 371usize),
                    (268435454u32, 405usize),
                    (134217727u32, 371usize),
                    (1879048194u32, 396usize),
                    (134217455u32, 397usize),
                    (536870912u32, 371usize),
                    (1476395009u32, 400usize),
                    (536870844u32, 401usize),
                    (268435454u32, 406usize),
                    (8388608u32, 313usize),
                    (2004877313u32, 371usize),
                    (134217455u32, 394usize),
                    (1879048194u32, 397usize),
                    (2097152u32, 313usize),
                    (2011168769u32, 371usize),
                    (536870844u32, 398usize),
                    (1476395009u32, 401usize),
                    (268435454u32, 407usize),
                    (134217727u32, 370usize),
                    (1879048194u32, 394usize),
                    (134217455u32, 395usize),
                    (536870912u32, 370usize),
                    (1476395009u32, 398usize),
                    (536870844u32, 399usize),
                    (268435454u32, 408usize),
                    (8388608u32, 312usize),
                    (2004877313u32, 370usize),
                    (1879048194u32, 395usize),
                    (134217455u32, 396usize),
                    (2097152u32, 312usize),
                    (2011168769u32, 370usize),
                    (1476395009u32, 399usize),
                    (536870844u32, 400usize),
                    (268435454u32, 409usize),
                    (268435454u32, 406usize),
                    (4194304u32, 312usize),
                    (2009071617u32, 370usize),
                    (939524097u32, 403usize),
                    (1073741688u32, 404usize),
                    (268435454u32, 410usize),
                    (268435454u32, 407usize),
                    (1073741824u32, 371usize),
                    (939524097u32, 404usize),
                    (1073741688u32, 405usize),
                    (268435454u32, 411usize),
                    (268435454u32, 408usize),
                    (4194304u32, 313usize),
                    (2009071617u32, 371usize),
                    (939524097u32, 405usize),
                    (268435454u32, 412usize),
                    (268435454u32, 409usize),
                    (268435454u32, 413usize),
                    (268435454u32, 418usize),
                    (268435454u32, 418usize),
                    (268435454u32, 419usize),
                    (268435454u32, 419usize),
                    (268435454u32, 422usize),
                    (268435454u32, 434usize),
                    (16777216u32, 6usize),
                    (1996488705u32, 422usize),
                    (268435454u32, 435usize),
                    (268435454u32, 423usize),
                    (268435454u32, 436usize),
                    (16777216u32, 7usize),
                    (1996488705u32, 423usize),
                    (268435454u32, 437usize),
                    (268435454u32, 422usize),
                    (268435454u32, 438usize),
                    (16777216u32, 6usize),
                    (1996488705u32, 422usize),
                    (268435454u32, 439usize),
                    (268435454u32, 423usize),
                    (268435454u32, 440usize),
                    (16777216u32, 7usize),
                    (1996488705u32, 423usize),
                    (268435454u32, 441usize),
                    (268435454u32, 422usize),
                    (268435454u32, 442usize),
                    (16777216u32, 6usize),
                    (1996488705u32, 422usize),
                    (268435454u32, 443usize),
                    (268435454u32, 423usize),
                    (268435454u32, 444usize),
                    (16777216u32, 7usize),
                    (1996488705u32, 423usize),
                    (268435454u32, 445usize),
                    (1073741824u32, 422usize),
                    (939524097u32, 434usize),
                    (1073741688u32, 435usize),
                    (524288u32, 6usize),
                    (2012741633u32, 422usize),
                    (1879048193u32, 439usize),
                    (134217711u32, 440usize),
                    (268435454u32, 446usize),
                    (4194304u32, 6usize),
                    (2009071617u32, 422usize),
                    (939524097u32, 435usize),
                    (1073741688u32, 436usize),
                    (134217728u32, 423usize),
                    (1879048193u32, 440usize),
                    (134217711u32, 441usize),
                    (268435454u32, 447usize),
                    (1073741824u32, 423usize),
                    (939524097u32, 436usize),
                    (1073741688u32, 437usize),
                    (524288u32, 7usize),
                    (2012741633u32, 423usize),
                    (134217711u32, 438usize),
                    (1879048193u32, 441usize),
                    (268435454u32, 448usize),
                    (4194304u32, 7usize),
                    (2009071617u32, 423usize),
                    (1073741688u32, 434usize),
                    (939524097u32, 437usize),
                    (134217728u32, 422usize),
                    (1879048193u32, 438usize),
                    (134217711u32, 439usize),
                    (268435454u32, 449usize),
                    (268435454u32, 446usize),
                    (67108864u32, 423usize),
                    (1946157057u32, 444usize),
                    (1073741816u32, 445usize),
                    (268435454u32, 450usize),
                    (268435454u32, 447usize),
                    (262144u32, 7usize),
                    (2013003777u32, 423usize),
                    (1073741816u32, 442usize),
                    (1946157057u32, 445usize),
                    (268435454u32, 451usize),
                    (268435454u32, 448usize),
                    (67108864u32, 422usize),
                    (1946157057u32, 442usize),
                    (1073741816u32, 443usize),
                    (268435454u32, 452usize),
                    (268435454u32, 449usize),
                    (262144u32, 6usize),
                    (2013003777u32, 422usize),
                    (1946157057u32, 443usize),
                    (1073741816u32, 444usize),
                    (268435454u32, 453usize),
                    (268435454u32, 428usize),
                    (268435454u32, 456usize),
                    (16777216u32, 30usize),
                    (1996488705u32, 428usize),
                    (268435454u32, 457usize),
                    (268435454u32, 429usize),
                    (268435454u32, 458usize),
                    (16777216u32, 31usize),
                    (1996488705u32, 429usize),
                    (268435454u32, 459usize),
                    (268435454u32, 428usize),
                    (268435454u32, 460usize),
                    (16777216u32, 30usize),
                    (1996488705u32, 428usize),
                    (268435454u32, 461usize),
                    (268435454u32, 429usize),
                    (268435454u32, 462usize),
                    (16777216u32, 31usize),
                    (1996488705u32, 429usize),
                    (268435454u32, 463usize),
                    (268435454u32, 428usize),
                    (268435454u32, 464usize),
                    (16777216u32, 30usize),
                    (1996488705u32, 428usize),
                    (268435454u32, 465usize),
                    (268435454u32, 429usize),
                    (268435454u32, 466usize),
                    (16777216u32, 31usize),
                    (1996488705u32, 429usize),
                    (268435454u32, 467usize),
                    (67108864u32, 428usize),
                    (1946157057u32, 456usize),
                    (1073741816u32, 457usize),
                    (2097152u32, 30usize),
                    (2011168769u32, 428usize),
                    (1476395009u32, 461usize),
                    (536870844u32, 462usize),
                    (268435454u32, 468usize),
                    (262144u32, 30usize),
                    (2013003777u32, 428usize),
                    (1946157057u32, 457usize),
                    (1073741816u32, 458usize),
                    (536870912u32, 429usize),
                    (1476395009u32, 462usize),
                    (536870844u32, 463usize),
                    (268435454u32, 469usize),
                    (67108864u32, 429usize),
                    (1946157057u32, 458usize),
                    (1073741816u32, 459usize),
                    (2097152u32, 31usize),
                    (2011168769u32, 429usize),
                    (536870844u32, 460usize),
                    (1476395009u32, 463usize),
                    (268435454u32, 470usize),
                    (262144u32, 31usize),
                    (2013003777u32, 429usize),
                    (1073741816u32, 456usize),
                    (1946157057u32, 459usize),
                    (536870912u32, 428usize),
                    (1476395009u32, 460usize),
                    (536870844u32, 461usize),
                    (268435454u32, 471usize),
                    (268435454u32, 468usize),
                    (8388608u32, 31usize),
                    (2004877313u32, 429usize),
                    (134217455u32, 464usize),
                    (1879048194u32, 467usize),
                    (268435454u32, 472usize),
                    (268435454u32, 469usize),
                    (134217727u32, 428usize),
                    (1879048194u32, 464usize),
                    (134217455u32, 465usize),
                    (268435454u32, 473usize),
                    (268435454u32, 470usize),
                    (8388608u32, 30usize),
                    (2004877313u32, 428usize),
                    (1879048194u32, 465usize),
                    (134217455u32, 466usize),
                    (268435454u32, 474usize),
                    (268435454u32, 471usize),
                    (134217727u32, 429usize),
                    (1879048194u32, 466usize),
                    (134217455u32, 467usize),
                    (268435454u32, 475usize),
                    (268435454u32, 428usize),
                    (268435454u32, 430usize),
                    (268435454u32, 478usize),
                    (16777216u32, 30usize),
                    (1996488705u32, 428usize),
                    (16777216u32, 36usize),
                    (1996488705u32, 430usize),
                    (268435454u32, 479usize),
                    (268435454u32, 429usize),
                    (268435454u32, 431usize),
                    (268435454u32, 480usize),
                    (16777216u32, 31usize),
                    (1996488705u32, 429usize),
                    (16777216u32, 37usize),
                    (1996488705u32, 431usize),
                    (268435454u32, 481usize),
                    (268435454u32, 428usize),
                    (268435454u32, 432usize),
                    (268435454u32, 482usize),
                    (16777216u32, 30usize),
                    (1996488705u32, 428usize),
                    (16777216u32, 42usize),
                    (1996488705u32, 432usize),
                    (268435454u32, 483usize),
                    (268435454u32, 429usize),
                    (268435454u32, 433usize),
                    (268435454u32, 484usize),
                    (16777216u32, 31usize),
                    (1996488705u32, 429usize),
                    (16777216u32, 43usize),
                    (1996488705u32, 433usize),
                    (268435454u32, 485usize),
                    (268435454u32, 422usize),
                    (268435454u32, 424usize),
                    (268435454u32, 488usize),
                    (16777216u32, 6usize),
                    (1996488705u32, 422usize),
                    (16777216u32, 12usize),
                    (1996488705u32, 424usize),
                    (268435454u32, 489usize),
                    (268435454u32, 423usize),
                    (268435454u32, 425usize),
                    (268435454u32, 490usize),
                    (16777216u32, 7usize),
                    (1996488705u32, 423usize),
                    (16777216u32, 13usize),
                    (1996488705u32, 425usize),
                    (268435454u32, 491usize),
                    (268435454u32, 426usize),
                    (268435454u32, 422usize),
                    (268435454u32, 424usize),
                    (1476395013u32, 488usize),
                    (268435454u32, 492usize),
                    (16777216u32, 18usize),
                    (1996488705u32, 426usize),
                    (16777216u32, 6usize),
                    (16777216u32, 12usize),
                    (1996488705u32, 422usize),
                    (1996488705u32, 424usize),
                    (1476395013u32, 489usize),
                    (268435454u32, 493usize),
                    (268435454u32, 427usize),
                    (268435454u32, 423usize),
                    (268435454u32, 425usize),
                    (1476395013u32, 490usize),
                    (268435454u32, 494usize),
                    (16777216u32, 19usize),
                    (1996488705u32, 427usize),
                    (16777216u32, 7usize),
                    (16777216u32, 13usize),
                    (1996488705u32, 423usize),
                    (1996488705u32, 425usize),
                    (1476395013u32, 491usize),
                    (268435454u32, 495usize),
                    (268435454u32, 500usize),
                    (268435454u32, 500usize),
                    (268435454u32, 501usize),
                    (268435454u32, 501usize),
                    (268435454u32, 504usize),
                    (268435454u32, 504usize),
                    (268435454u32, 505usize),
                    (268435454u32, 505usize),
                    (268435454u32, 508usize),
                    (268435454u32, 508usize),
                    (268435454u32, 509usize),
                    (268435454u32, 509usize),
                    (268435454u32, 512usize),
                    (268435454u32, 524usize),
                    (16777216u32, 502usize),
                    (1996488705u32, 512usize),
                    (268435454u32, 525usize),
                    (268435454u32, 513usize),
                    (268435454u32, 526usize),
                    (16777216u32, 503usize),
                    (1996488705u32, 513usize),
                    (268435454u32, 527usize),
                    (268435454u32, 512usize),
                    (268435454u32, 528usize),
                    (16777216u32, 502usize),
                    (1996488705u32, 512usize),
                    (268435454u32, 529usize),
                    (268435454u32, 513usize),
                    (268435454u32, 530usize),
                    (16777216u32, 503usize),
                    (1996488705u32, 513usize),
                    (268435454u32, 531usize),
                    (268435454u32, 512usize),
                    (268435454u32, 532usize),
                    (16777216u32, 502usize),
                    (1996488705u32, 512usize),
                    (268435454u32, 533usize),
                    (268435454u32, 513usize),
                    (268435454u32, 534usize),
                    (16777216u32, 503usize),
                    (1996488705u32, 513usize),
                    (268435454u32, 535usize),
                    (1073741824u32, 512usize),
                    (939524097u32, 524usize),
                    (1073741688u32, 525usize),
                    (524288u32, 502usize),
                    (2012741633u32, 512usize),
                    (1879048193u32, 529usize),
                    (134217711u32, 530usize),
                    (268435454u32, 536usize),
                    (4194304u32, 502usize),
                    (2009071617u32, 512usize),
                    (939524097u32, 525usize),
                    (1073741688u32, 526usize),
                    (134217728u32, 513usize),
                    (1879048193u32, 530usize),
                    (134217711u32, 531usize),
                    (268435454u32, 537usize),
                    (1073741824u32, 513usize),
                    (939524097u32, 526usize),
                    (1073741688u32, 527usize),
                    (524288u32, 503usize),
                    (2012741633u32, 513usize),
                    (134217711u32, 528usize),
                    (1879048193u32, 531usize),
                    (268435454u32, 538usize),
                    (4194304u32, 503usize),
                    (2009071617u32, 513usize),
                    (1073741688u32, 524usize),
                    (939524097u32, 527usize),
                    (134217728u32, 512usize),
                    (1879048193u32, 528usize),
                    (134217711u32, 529usize),
                    (268435454u32, 539usize),
                    (268435454u32, 536usize),
                    (67108864u32, 513usize),
                    (1946157057u32, 534usize),
                    (1073741816u32, 535usize),
                    (268435454u32, 540usize),
                    (268435454u32, 537usize),
                    (262144u32, 503usize),
                    (2013003777u32, 513usize),
                    (1073741816u32, 532usize),
                    (1946157057u32, 535usize),
                    (268435454u32, 541usize),
                    (268435454u32, 538usize),
                    (67108864u32, 512usize),
                    (1946157057u32, 532usize),
                    (1073741816u32, 533usize),
                    (268435454u32, 542usize),
                    (268435454u32, 539usize),
                    (262144u32, 502usize),
                    (2013003777u32, 512usize),
                    (1946157057u32, 533usize),
                    (1073741816u32, 534usize),
                    (268435454u32, 543usize),
                    (268435454u32, 518usize),
                    (268435454u32, 546usize),
                    (16777216u32, 506usize),
                    (1996488705u32, 518usize),
                    (268435454u32, 547usize),
                    (268435454u32, 519usize),
                    (268435454u32, 548usize),
                    (16777216u32, 507usize),
                    (1996488705u32, 519usize),
                    (268435454u32, 549usize),
                    (268435454u32, 518usize),
                    (268435454u32, 550usize),
                    (16777216u32, 506usize),
                    (1996488705u32, 518usize),
                    (268435454u32, 551usize),
                    (268435454u32, 519usize),
                    (268435454u32, 552usize),
                    (16777216u32, 507usize),
                    (1996488705u32, 519usize),
                    (268435454u32, 553usize),
                    (268435454u32, 518usize),
                    (268435454u32, 554usize),
                    (16777216u32, 506usize),
                    (1996488705u32, 518usize),
                    (268435454u32, 555usize),
                    (268435454u32, 519usize),
                    (268435454u32, 556usize),
                    (16777216u32, 507usize),
                    (1996488705u32, 519usize),
                    (268435454u32, 557usize),
                    (67108864u32, 518usize),
                    (1946157057u32, 546usize),
                    (1073741816u32, 547usize),
                    (2097152u32, 506usize),
                    (2011168769u32, 518usize),
                    (1476395009u32, 551usize),
                    (536870844u32, 552usize),
                    (268435454u32, 558usize),
                    (262144u32, 506usize),
                    (2013003777u32, 518usize),
                    (1946157057u32, 547usize),
                    (1073741816u32, 548usize),
                    (536870912u32, 519usize),
                    (1476395009u32, 552usize),
                    (536870844u32, 553usize),
                    (268435454u32, 559usize),
                    (67108864u32, 519usize),
                    (1946157057u32, 548usize),
                    (1073741816u32, 549usize),
                    (2097152u32, 507usize),
                    (2011168769u32, 519usize),
                    (536870844u32, 550usize),
                    (1476395009u32, 553usize),
                    (268435454u32, 560usize),
                    (262144u32, 507usize),
                    (2013003777u32, 519usize),
                    (1073741816u32, 546usize),
                    (1946157057u32, 549usize),
                    (536870912u32, 518usize),
                    (1476395009u32, 550usize),
                    (536870844u32, 551usize),
                    (268435454u32, 561usize),
                    (268435454u32, 558usize),
                    (8388608u32, 507usize),
                    (2004877313u32, 519usize),
                    (134217455u32, 554usize),
                    (1879048194u32, 557usize),
                    (268435454u32, 562usize),
                    (268435454u32, 559usize),
                    (134217727u32, 518usize),
                    (1879048194u32, 554usize),
                    (134217455u32, 555usize),
                    (268435454u32, 563usize),
                    (268435454u32, 560usize),
                    (8388608u32, 506usize),
                    (2004877313u32, 518usize),
                    (1879048194u32, 555usize),
                    (134217455u32, 556usize),
                    (268435454u32, 564usize),
                    (268435454u32, 561usize),
                    (134217727u32, 519usize),
                    (1879048194u32, 556usize),
                    (134217455u32, 557usize),
                    (268435454u32, 565usize),
                    (268435454u32, 518usize),
                    (268435454u32, 520usize),
                    (268435454u32, 568usize),
                    (16777216u32, 506usize),
                    (1996488705u32, 518usize),
                    (16777216u32, 30usize),
                    (1996488705u32, 520usize),
                    (268435454u32, 569usize),
                    (268435454u32, 519usize),
                    (268435454u32, 521usize),
                    (268435454u32, 570usize),
                    (16777216u32, 507usize),
                    (1996488705u32, 519usize),
                    (16777216u32, 31usize),
                    (1996488705u32, 521usize),
                    (268435454u32, 571usize),
                    (268435454u32, 518usize),
                    (268435454u32, 522usize),
                    (268435454u32, 572usize),
                    (16777216u32, 506usize),
                    (1996488705u32, 518usize),
                    (16777216u32, 36usize),
                    (1996488705u32, 522usize),
                    (268435454u32, 573usize),
                    (268435454u32, 519usize),
                    (268435454u32, 523usize),
                    (268435454u32, 574usize),
                    (16777216u32, 507usize),
                    (1996488705u32, 519usize),
                    (16777216u32, 37usize),
                    (1996488705u32, 523usize),
                    (268435454u32, 575usize),
                    (268435454u32, 512usize),
                    (268435454u32, 514usize),
                    (268435454u32, 578usize),
                    (16777216u32, 502usize),
                    (1996488705u32, 512usize),
                    (16777216u32, 6usize),
                    (1996488705u32, 514usize),
                    (268435454u32, 579usize),
                    (268435454u32, 513usize),
                    (268435454u32, 515usize),
                    (268435454u32, 580usize),
                    (16777216u32, 503usize),
                    (1996488705u32, 513usize),
                    (16777216u32, 7usize),
                    (1996488705u32, 515usize),
                    (268435454u32, 581usize),
                    (268435454u32, 516usize),
                    (268435454u32, 512usize),
                    (268435454u32, 514usize),
                    (1476395013u32, 578usize),
                    (268435454u32, 582usize),
                    (16777216u32, 12usize),
                    (1996488705u32, 516usize),
                    (16777216u32, 6usize),
                    (16777216u32, 502usize),
                    (1996488705u32, 512usize),
                    (1996488705u32, 514usize),
                    (1476395013u32, 579usize),
                    (268435454u32, 583usize),
                    (268435454u32, 517usize),
                    (268435454u32, 513usize),
                    (268435454u32, 515usize),
                    (1476395013u32, 580usize),
                    (268435454u32, 584usize),
                    (16777216u32, 13usize),
                    (1996488705u32, 517usize),
                    (16777216u32, 7usize),
                    (16777216u32, 503usize),
                    (1996488705u32, 513usize),
                    (1996488705u32, 515usize),
                    (1476395013u32, 581usize),
                    (268435454u32, 585usize),
                    (268435454u32, 590usize),
                    (268435454u32, 590usize),
                    (268435454u32, 591usize),
                    (268435454u32, 591usize),
                    (268435454u32, 594usize),
                    (268435454u32, 594usize),
                    (268435454u32, 595usize),
                    (268435454u32, 595usize),
                    (268435454u32, 598usize),
                    (268435454u32, 598usize),
                    (268435454u32, 599usize),
                    (268435454u32, 599usize),
                    (268435454u32, 602usize),
                    (268435454u32, 614usize),
                    (16777216u32, 592usize),
                    (1996488705u32, 602usize),
                    (268435454u32, 615usize),
                    (268435454u32, 603usize),
                    (268435454u32, 616usize),
                    (16777216u32, 593usize),
                    (1996488705u32, 603usize),
                    (268435454u32, 617usize),
                    (268435454u32, 602usize),
                    (268435454u32, 618usize),
                    (16777216u32, 592usize),
                    (1996488705u32, 602usize),
                    (268435454u32, 619usize),
                    (268435454u32, 603usize),
                    (268435454u32, 620usize),
                    (16777216u32, 593usize),
                    (1996488705u32, 603usize),
                    (268435454u32, 621usize),
                    (268435454u32, 602usize),
                    (268435454u32, 622usize),
                    (16777216u32, 592usize),
                    (1996488705u32, 602usize),
                    (268435454u32, 623usize),
                    (268435454u32, 603usize),
                    (268435454u32, 624usize),
                    (16777216u32, 593usize),
                    (1996488705u32, 603usize),
                    (268435454u32, 625usize),
                    (1073741824u32, 602usize),
                    (939524097u32, 614usize),
                    (1073741688u32, 615usize),
                    (524288u32, 592usize),
                    (2012741633u32, 602usize),
                    (1879048193u32, 619usize),
                    (134217711u32, 620usize),
                    (268435454u32, 626usize),
                    (4194304u32, 592usize),
                    (2009071617u32, 602usize),
                    (939524097u32, 615usize),
                    (1073741688u32, 616usize),
                    (134217728u32, 603usize),
                    (1879048193u32, 620usize),
                    (134217711u32, 621usize),
                    (268435454u32, 627usize),
                    (1073741824u32, 603usize),
                    (939524097u32, 616usize),
                    (1073741688u32, 617usize),
                    (524288u32, 593usize),
                    (2012741633u32, 603usize),
                    (134217711u32, 618usize),
                    (1879048193u32, 621usize),
                    (268435454u32, 628usize),
                    (4194304u32, 593usize),
                    (2009071617u32, 603usize),
                    (1073741688u32, 614usize),
                    (939524097u32, 617usize),
                    (134217728u32, 602usize),
                    (1879048193u32, 618usize),
                    (134217711u32, 619usize),
                    (268435454u32, 629usize),
                    (268435454u32, 626usize),
                    (67108864u32, 603usize),
                    (1946157057u32, 624usize),
                    (1073741816u32, 625usize),
                    (268435454u32, 630usize),
                    (268435454u32, 627usize),
                    (262144u32, 593usize),
                    (2013003777u32, 603usize),
                    (1073741816u32, 622usize),
                    (1946157057u32, 625usize),
                    (268435454u32, 631usize),
                    (268435454u32, 628usize),
                    (67108864u32, 602usize),
                    (1946157057u32, 622usize),
                    (1073741816u32, 623usize),
                    (268435454u32, 632usize),
                    (268435454u32, 629usize),
                    (262144u32, 592usize),
                    (2013003777u32, 602usize),
                    (1946157057u32, 623usize),
                    (1073741816u32, 624usize),
                    (268435454u32, 633usize),
                    (268435454u32, 608usize),
                    (268435454u32, 636usize),
                    (16777216u32, 596usize),
                    (1996488705u32, 608usize),
                    (268435454u32, 637usize),
                    (268435454u32, 609usize),
                    (268435454u32, 638usize),
                    (16777216u32, 597usize),
                    (1996488705u32, 609usize),
                    (268435454u32, 639usize),
                    (268435454u32, 608usize),
                    (268435454u32, 640usize),
                    (16777216u32, 596usize),
                    (1996488705u32, 608usize),
                    (268435454u32, 641usize),
                    (268435454u32, 609usize),
                    (268435454u32, 642usize),
                    (16777216u32, 597usize),
                    (1996488705u32, 609usize),
                    (268435454u32, 643usize),
                    (268435454u32, 608usize),
                    (268435454u32, 644usize),
                    (16777216u32, 596usize),
                    (1996488705u32, 608usize),
                    (268435454u32, 645usize),
                    (268435454u32, 609usize),
                    (268435454u32, 646usize),
                    (16777216u32, 597usize),
                    (1996488705u32, 609usize),
                    (268435454u32, 647usize),
                    (67108864u32, 608usize),
                    (1946157057u32, 636usize),
                    (1073741816u32, 637usize),
                    (2097152u32, 596usize),
                    (2011168769u32, 608usize),
                    (1476395009u32, 641usize),
                    (536870844u32, 642usize),
                    (268435454u32, 648usize),
                    (262144u32, 596usize),
                    (2013003777u32, 608usize),
                    (1946157057u32, 637usize),
                    (1073741816u32, 638usize),
                    (536870912u32, 609usize),
                    (1476395009u32, 642usize),
                    (536870844u32, 643usize),
                    (268435454u32, 649usize),
                    (67108864u32, 609usize),
                    (1946157057u32, 638usize),
                    (1073741816u32, 639usize),
                    (2097152u32, 597usize),
                    (2011168769u32, 609usize),
                    (536870844u32, 640usize),
                    (1476395009u32, 643usize),
                    (268435454u32, 650usize),
                    (262144u32, 597usize),
                    (2013003777u32, 609usize),
                    (1073741816u32, 636usize),
                    (1946157057u32, 639usize),
                    (536870912u32, 608usize),
                    (1476395009u32, 640usize),
                    (536870844u32, 641usize),
                    (268435454u32, 651usize),
                    (268435454u32, 648usize),
                    (8388608u32, 597usize),
                    (2004877313u32, 609usize),
                    (134217455u32, 644usize),
                    (1879048194u32, 647usize),
                    (268435454u32, 652usize),
                    (268435454u32, 649usize),
                    (134217727u32, 608usize),
                    (1879048194u32, 644usize),
                    (134217455u32, 645usize),
                    (268435454u32, 653usize),
                    (268435454u32, 650usize),
                    (8388608u32, 596usize),
                    (2004877313u32, 608usize),
                    (1879048194u32, 645usize),
                    (134217455u32, 646usize),
                    (268435454u32, 654usize),
                    (268435454u32, 651usize),
                    (134217727u32, 609usize),
                    (1879048194u32, 646usize),
                    (134217455u32, 647usize),
                    (268435454u32, 655usize),
                    (268435454u32, 608usize),
                    (268435454u32, 610usize),
                    (268435454u32, 658usize),
                    (16777216u32, 596usize),
                    (1996488705u32, 608usize),
                    (16777216u32, 506usize),
                    (1996488705u32, 610usize),
                    (268435454u32, 659usize),
                    (268435454u32, 609usize),
                    (268435454u32, 611usize),
                    (268435454u32, 660usize),
                    (16777216u32, 597usize),
                    (1996488705u32, 609usize),
                    (16777216u32, 507usize),
                    (1996488705u32, 611usize),
                    (268435454u32, 661usize),
                    (268435454u32, 608usize),
                    (268435454u32, 612usize),
                    (268435454u32, 662usize),
                    (16777216u32, 596usize),
                    (1996488705u32, 608usize),
                    (16777216u32, 30usize),
                    (1996488705u32, 612usize),
                    (268435454u32, 663usize),
                    (268435454u32, 609usize),
                    (268435454u32, 613usize),
                    (268435454u32, 664usize),
                    (16777216u32, 597usize),
                    (1996488705u32, 609usize),
                    (16777216u32, 31usize),
                    (1996488705u32, 613usize),
                    (268435454u32, 665usize),
                    (268435454u32, 602usize),
                    (268435454u32, 604usize),
                    (268435454u32, 668usize),
                    (16777216u32, 592usize),
                    (1996488705u32, 602usize),
                    (16777216u32, 502usize),
                    (1996488705u32, 604usize),
                    (268435454u32, 669usize),
                    (268435454u32, 603usize),
                    (268435454u32, 605usize),
                    (268435454u32, 670usize),
                    (16777216u32, 593usize),
                    (1996488705u32, 603usize),
                    (16777216u32, 503usize),
                    (1996488705u32, 605usize),
                    (268435454u32, 671usize),
                    (268435454u32, 606usize),
                    (268435454u32, 602usize),
                    (268435454u32, 604usize),
                    (1476395013u32, 668usize),
                    (268435454u32, 672usize),
                    (16777216u32, 6usize),
                    (1996488705u32, 606usize),
                    (16777216u32, 502usize),
                    (16777216u32, 592usize),
                    (1996488705u32, 602usize),
                    (1996488705u32, 604usize),
                    (1476395013u32, 669usize),
                    (268435454u32, 673usize),
                    (268435454u32, 607usize),
                    (268435454u32, 603usize),
                    (268435454u32, 605usize),
                    (1476395013u32, 670usize),
                    (268435454u32, 674usize),
                    (16777216u32, 7usize),
                    (1996488705u32, 607usize),
                    (16777216u32, 503usize),
                    (16777216u32, 593usize),
                    (1996488705u32, 603usize),
                    (1996488705u32, 605usize),
                    (1476395013u32, 671usize),
                    (268435454u32, 675usize),
                    (268435454u32, 680usize),
                    (268435454u32, 680usize),
                    (268435454u32, 681usize),
                    (268435454u32, 681usize),
                    (268435454u32, 684usize),
                    (268435454u32, 684usize),
                    (268435454u32, 685usize),
                    (268435454u32, 685usize),
                    (268435454u32, 688usize),
                    (268435454u32, 688usize),
                    (268435454u32, 689usize),
                    (268435454u32, 689usize),
                    (268435454u32, 692usize),
                    (268435454u32, 704usize),
                    (16777216u32, 682usize),
                    (1996488705u32, 692usize),
                    (268435454u32, 705usize),
                    (268435454u32, 693usize),
                    (268435454u32, 706usize),
                    (16777216u32, 683usize),
                    (1996488705u32, 693usize),
                    (268435454u32, 707usize),
                    (268435454u32, 692usize),
                    (268435454u32, 708usize),
                    (16777216u32, 682usize),
                    (1996488705u32, 692usize),
                    (268435454u32, 709usize),
                    (268435454u32, 693usize),
                    (268435454u32, 710usize),
                    (16777216u32, 683usize),
                    (1996488705u32, 693usize),
                    (268435454u32, 711usize),
                    (268435454u32, 692usize),
                    (268435454u32, 712usize),
                    (16777216u32, 682usize),
                    (1996488705u32, 692usize),
                    (268435454u32, 713usize),
                    (268435454u32, 693usize),
                    (268435454u32, 714usize),
                    (16777216u32, 683usize),
                    (1996488705u32, 693usize),
                    (268435454u32, 715usize),
                    (1073741824u32, 692usize),
                    (939524097u32, 704usize),
                    (1073741688u32, 705usize),
                    (524288u32, 682usize),
                    (2012741633u32, 692usize),
                    (1879048193u32, 709usize),
                    (134217711u32, 710usize),
                    (268435454u32, 716usize),
                    (4194304u32, 682usize),
                    (2009071617u32, 692usize),
                    (939524097u32, 705usize),
                    (1073741688u32, 706usize),
                    (134217728u32, 693usize),
                    (1879048193u32, 710usize),
                    (134217711u32, 711usize),
                    (268435454u32, 717usize),
                    (1073741824u32, 693usize),
                    (939524097u32, 706usize),
                    (1073741688u32, 707usize),
                    (524288u32, 683usize),
                    (2012741633u32, 693usize),
                    (134217711u32, 708usize),
                    (1879048193u32, 711usize),
                    (268435454u32, 718usize),
                    (4194304u32, 683usize),
                    (2009071617u32, 693usize),
                    (1073741688u32, 704usize),
                    (939524097u32, 707usize),
                    (134217728u32, 692usize),
                    (1879048193u32, 708usize),
                    (134217711u32, 709usize),
                    (268435454u32, 719usize),
                    (268435454u32, 716usize),
                    (67108864u32, 693usize),
                    (1946157057u32, 714usize),
                    (1073741816u32, 715usize),
                    (268435454u32, 720usize),
                    (268435454u32, 717usize),
                    (262144u32, 683usize),
                    (2013003777u32, 693usize),
                    (1073741816u32, 712usize),
                    (1946157057u32, 715usize),
                    (268435454u32, 721usize),
                    (268435454u32, 718usize),
                    (67108864u32, 692usize),
                    (1946157057u32, 712usize),
                    (1073741816u32, 713usize),
                    (268435454u32, 722usize),
                    (268435454u32, 719usize),
                    (262144u32, 682usize),
                    (2013003777u32, 692usize),
                    (1946157057u32, 713usize),
                    (1073741816u32, 714usize),
                    (268435454u32, 723usize),
                    (268435454u32, 698usize),
                    (268435454u32, 726usize),
                    (16777216u32, 686usize),
                    (1996488705u32, 698usize),
                    (268435454u32, 727usize),
                    (268435454u32, 699usize),
                    (268435454u32, 728usize),
                    (16777216u32, 687usize),
                    (1996488705u32, 699usize),
                    (268435454u32, 729usize),
                    (268435454u32, 698usize),
                    (268435454u32, 730usize),
                    (16777216u32, 686usize),
                    (1996488705u32, 698usize),
                    (268435454u32, 731usize),
                    (268435454u32, 699usize),
                    (268435454u32, 732usize),
                    (16777216u32, 687usize),
                    (1996488705u32, 699usize),
                    (268435454u32, 733usize),
                    (268435454u32, 698usize),
                    (268435454u32, 734usize),
                    (16777216u32, 686usize),
                    (1996488705u32, 698usize),
                    (268435454u32, 735usize),
                    (268435454u32, 699usize),
                    (268435454u32, 736usize),
                    (16777216u32, 687usize),
                    (1996488705u32, 699usize),
                    (268435454u32, 737usize),
                    (67108864u32, 698usize),
                    (1946157057u32, 726usize),
                    (1073741816u32, 727usize),
                    (2097152u32, 686usize),
                    (2011168769u32, 698usize),
                    (1476395009u32, 731usize),
                    (536870844u32, 732usize),
                    (268435454u32, 738usize),
                    (262144u32, 686usize),
                    (2013003777u32, 698usize),
                    (1946157057u32, 727usize),
                    (1073741816u32, 728usize),
                    (536870912u32, 699usize),
                    (1476395009u32, 732usize),
                    (536870844u32, 733usize),
                    (268435454u32, 739usize),
                    (67108864u32, 699usize),
                    (1946157057u32, 728usize),
                    (1073741816u32, 729usize),
                    (2097152u32, 687usize),
                    (2011168769u32, 699usize),
                    (536870844u32, 730usize),
                    (1476395009u32, 733usize),
                    (268435454u32, 740usize),
                    (262144u32, 687usize),
                    (2013003777u32, 699usize),
                    (1073741816u32, 726usize),
                    (1946157057u32, 729usize),
                    (536870912u32, 698usize),
                    (1476395009u32, 730usize),
                    (536870844u32, 731usize),
                    (268435454u32, 741usize),
                    (268435454u32, 738usize),
                    (8388608u32, 687usize),
                    (2004877313u32, 699usize),
                    (134217455u32, 734usize),
                    (1879048194u32, 737usize),
                    (268435454u32, 742usize),
                    (268435454u32, 739usize),
                    (134217727u32, 698usize),
                    (1879048194u32, 734usize),
                    (134217455u32, 735usize),
                    (268435454u32, 743usize),
                    (268435454u32, 740usize),
                    (8388608u32, 686usize),
                    (2004877313u32, 698usize),
                    (1879048194u32, 735usize),
                    (134217455u32, 736usize),
                    (268435454u32, 744usize),
                    (268435454u32, 741usize),
                    (134217727u32, 699usize),
                    (1879048194u32, 736usize),
                    (134217455u32, 737usize),
                    (268435454u32, 745usize),
                    (268435454u32, 698usize),
                    (268435454u32, 700usize),
                    (268435454u32, 748usize),
                    (16777216u32, 686usize),
                    (1996488705u32, 698usize),
                    (16777216u32, 596usize),
                    (1996488705u32, 700usize),
                    (268435454u32, 749usize),
                    (268435454u32, 699usize),
                    (268435454u32, 701usize),
                    (268435454u32, 750usize),
                    (16777216u32, 687usize),
                    (1996488705u32, 699usize),
                    (16777216u32, 597usize),
                    (1996488705u32, 701usize),
                    (268435454u32, 751usize),
                    (268435454u32, 698usize),
                    (268435454u32, 702usize),
                    (268435454u32, 752usize),
                    (16777216u32, 686usize),
                    (1996488705u32, 698usize),
                    (16777216u32, 506usize),
                    (1996488705u32, 702usize),
                    (268435454u32, 753usize),
                    (268435454u32, 699usize),
                    (268435454u32, 703usize),
                    (268435454u32, 754usize),
                    (16777216u32, 687usize),
                    (1996488705u32, 699usize),
                    (16777216u32, 507usize),
                    (1996488705u32, 703usize),
                    (268435454u32, 755usize),
                    (268435454u32, 692usize),
                    (268435454u32, 694usize),
                    (268435454u32, 758usize),
                    (16777216u32, 682usize),
                    (1996488705u32, 692usize),
                    (16777216u32, 592usize),
                    (1996488705u32, 694usize),
                    (268435454u32, 759usize),
                    (268435454u32, 693usize),
                    (268435454u32, 695usize),
                    (268435454u32, 760usize),
                    (16777216u32, 683usize),
                    (1996488705u32, 693usize),
                    (16777216u32, 593usize),
                    (1996488705u32, 695usize),
                    (268435454u32, 761usize),
                    (268435454u32, 696usize),
                    (268435454u32, 692usize),
                    (268435454u32, 694usize),
                    (1476395013u32, 758usize),
                    (268435454u32, 762usize),
                    (16777216u32, 502usize),
                    (1996488705u32, 696usize),
                    (16777216u32, 592usize),
                    (16777216u32, 682usize),
                    (1996488705u32, 692usize),
                    (1996488705u32, 694usize),
                    (1476395013u32, 759usize),
                    (268435454u32, 763usize),
                    (268435454u32, 697usize),
                    (268435454u32, 693usize),
                    (268435454u32, 695usize),
                    (1476395013u32, 760usize),
                    (268435454u32, 764usize),
                    (16777216u32, 503usize),
                    (1996488705u32, 697usize),
                    (16777216u32, 593usize),
                    (16777216u32, 683usize),
                    (1996488705u32, 693usize),
                    (1996488705u32, 695usize),
                    (1476395013u32, 761usize),
                    (268435454u32, 765usize),
                    (268435454u32, 770usize),
                    (268435454u32, 770usize),
                    (268435454u32, 771usize),
                    (268435454u32, 771usize),
                    (268435454u32, 774usize),
                    (268435454u32, 774usize),
                    (268435454u32, 775usize),
                    (268435454u32, 775usize),
                    (268435454u32, 778usize),
                    (268435454u32, 778usize),
                ];
                let mut _vl = 0;
                while _vl < 415usize {
                    let (cached_idx, col_start, col_count) = VL_DESCS[_vl];
                    let mut expected: BabyBearExt6 = BabyBearExt6::ZERO;
                    let mut alpha_power: BabyBearExt6 = BabyBearExt6::ONE;
                    let mut _c = 0;
                    while _c < col_count {
                        let (col_constant, term_start, term_count) = VL_COLS[col_start + _c];
                        let mut col_val: BabyBearExt6 = BabyBearExt6::from_base(
                            BabyBearField::from_reduced_raw_repr(col_constant),
                        );
                        let mut _t = 0;
                        while _t < term_count {
                            let (coeff, dep_idx) = VL_TERMS[term_start + _t];
                            let mut t = *state.prev_claims.get_unchecked(dep_idx);
                            field_ops::mul_assign_by_base(
                                &mut t,
                                &BabyBearField::from_reduced_raw_repr(coeff),
                            );
                            field_ops::add_assign(&mut col_val, &t);
                            _t += 1;
                        }
                        let mut term = col_val;
                        field_ops::mul_assign(&mut term, &alpha_power);
                        field_ops::add_assign(&mut expected, &term);
                        field_ops::mul_assign(&mut alpha_power, &lookup_alpha);
                        _c += 1;
                    }
                    let cached = *state.prev_claims.get_unchecked(cached_idx);
                    if expected != cached {
                        return Err(E::gkr_vector_lookup_cache_relation_failed(0usize, _vl));
                    }
                    _vl += 1;
                }
            }
            {
                const VS_DESCS: [(usize, usize, usize); 1usize] = [(930usize, 0usize, 4usize)];
                const VS_DEPS: [usize; 4usize] = [810usize, 811usize, 812usize, 813usize];
                let mut _vs = 0;
                while _vs < 1usize {
                    let (cached_idx, dep_start, dep_count) = VS_DESCS[_vs];
                    let mut expected: BabyBearExt6 = BabyBearExt6::ZERO;
                    let mut alpha_power: BabyBearExt6 = BabyBearExt6::ONE;
                    let mut _d = 0;
                    while _d < dep_count {
                        let dep_idx = VS_DEPS[dep_start + _d];
                        let mut term = *state.prev_claims.get_unchecked(dep_idx);
                        field_ops::mul_assign(&mut term, &alpha_power);
                        field_ops::add_assign(&mut expected, &term);
                        field_ops::mul_assign(&mut alpha_power, &lookup_alpha);
                        _d += 1;
                    }
                    let cached = *state.prev_claims.get_unchecked(cached_idx);
                    if expected != cached {
                        return Err(E::gkr_permutation_cache_relation_failed(0usize, _vs));
                    }
                    _vs += 1;
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(0u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                let mut t_addr: BabyBearExt6 =
                    external_challenges.permutation_argument_linearization_challenges[0usize];
                field_ops::mul_assign_by_base(
                    &mut t_addr,
                    &BabyBearField::from_reduced_raw_repr(671088619u32),
                );
                field_ops::add_assign(&mut expected, &t_addr);
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(0usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(1usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(2usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(816usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 1usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(4usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(5usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(6usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(7usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(817usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 2usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(0u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                let mut t_addr: BabyBearExt6 =
                    external_challenges.permutation_argument_linearization_challenges[0usize];
                field_ops::mul_assign_by_base(
                    &mut t_addr,
                    &BabyBearField::from_reduced_raw_repr(671088619u32),
                );
                field_ops::add_assign(&mut expected, &t_addr);
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(2usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(818usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 3usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(8usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(9usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(819usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 4usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1073741816u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(10usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(11usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(12usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(13usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(820usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 5usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(134217711u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(16usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(17usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(18usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(19usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(821usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 6usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1073741816u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(14usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(15usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(822usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 7usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(134217711u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(20usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(21usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(823usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 8usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1207959527u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(22usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(23usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(24usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(25usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(824usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 9usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(268435422u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(28usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(29usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(30usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(31usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(825usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 10usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1207959527u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(26usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(27usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(826usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 11usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(268435422u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(32usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(33usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(827usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 12usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1342177238u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(34usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(35usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(36usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(37usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(828usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 13usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(402653133u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(40usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(41usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(42usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(43usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(829usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 14usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1342177238u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(38usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(39usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(830usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 15usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(402653133u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(44usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(45usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(831usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 16usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1476394949u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(46usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(47usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(48usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(49usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(832usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 17usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(0u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                let mut t_addr: BabyBearExt6 =
                    external_challenges.permutation_argument_linearization_challenges[0usize];
                field_ops::mul_assign_by_base(
                    &mut t_addr,
                    &BabyBearField::from_reduced_raw_repr(939524073u32),
                );
                field_ops::add_assign(&mut expected, &t_addr);
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(52usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(53usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(54usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(833usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 18usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(2usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1476394949u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(3usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(50usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(51usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(834usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 19usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(0u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                let mut t_addr: BabyBearExt6 =
                    external_challenges.permutation_argument_linearization_challenges[0usize];
                field_ops::mul_assign_by_base(
                    &mut t_addr,
                    &BabyBearField::from_reduced_raw_repr(939524073u32),
                );
                field_ops::add_assign(&mut expected, &t_addr);
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(54usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(835usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 20usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(56usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(57usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(58usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(59usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(836usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 21usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1073741816u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(62usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(63usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(64usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(65usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(837usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 22usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(60usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(61usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(838usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 23usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1073741816u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(66usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(67usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(839usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 24usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(134217711u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(68usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(69usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(70usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(71usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(840usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 25usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1207959527u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(74usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(75usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(76usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(77usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(841usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 26usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(134217711u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(72usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(73usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(842usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 27usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1207959527u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(78usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(79usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(843usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 28usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(268435422u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(80usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(81usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(82usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(83usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(844usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 29usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1342177238u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(86usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(87usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(88usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(89usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(845usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 30usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(268435422u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(84usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(85usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(846usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 31usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1342177238u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(90usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(91usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(847usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 32usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(402653133u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(92usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(93usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(94usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(95usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(848usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 33usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1476394949u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(98usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(99usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(100usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(101usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(849usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 34usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(402653133u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(96usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(97usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(850usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 35usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1476394949u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(102usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(103usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(851usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 36usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(536870844u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(104usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(105usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(106usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(107usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(852usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 37usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1610612660u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(110usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(111usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(112usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(113usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(853usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 38usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(536870844u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(108usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(109usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(854usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 39usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1610612660u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(114usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(115usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(855usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 40usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(671088555u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(116usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(117usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(118usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(119usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(856usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 41usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1744830371u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(122usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(123usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(124usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(125usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(857usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 42usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(671088555u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(120usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(121usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(858usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 43usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1744830371u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(126usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(127usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(859usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 44usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(805306266u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(128usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(129usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(130usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(131usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(860usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 45usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1879048082u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(134usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(135usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(136usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(137usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(861usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 46usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(805306266u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(132usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(133usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(862usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 47usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(1879048082u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(138usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(139usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(863usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 48usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(939523977u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(140usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(141usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(142usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(143usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(864usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 49usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(2013265793u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(146usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(147usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(148usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(149usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(865usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 50usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(939523977u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(144usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(145usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(866usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 51usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(268435454u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                {
                    let mut t_low: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[0usize];
                    let mut low = *state.prev_claims.get_unchecked(54usize);
                    field_ops::add_assign_base(
                        &mut low,
                        &BabyBearField::from_reduced_raw_repr(2013265793u32),
                    );
                    field_ops::mul_assign(&mut t_low, &low);
                    field_ops::add_assign(&mut expected, &t_low);
                }
                {
                    let mut t_high: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[1usize];
                    let high = *state.prev_claims.get_unchecked(55usize);
                    field_ops::mul_assign(&mut t_high, &high);
                    field_ops::add_assign(&mut expected, &t_high);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(150usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(151usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(867usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 52usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(0u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                let mut t_addr: BabyBearExt6 =
                    external_challenges.permutation_argument_linearization_challenges[0usize];
                field_ops::mul_assign_by_base(
                    &mut t_addr,
                    &BabyBearField::from_reduced_raw_repr(1207959527u32),
                );
                field_ops::add_assign(&mut expected, &t_addr);
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(152usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(153usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(154usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(155usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(868usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 53usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(0u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                let mut t_addr: BabyBearExt6 =
                    external_challenges.permutation_argument_linearization_challenges[0usize];
                field_ops::mul_assign_by_base(
                    &mut t_addr,
                    &BabyBearField::from_reduced_raw_repr(1879043922u32),
                );
                field_ops::add_assign(&mut expected, &t_addr);
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(0u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                let cached = *state.prev_claims.get_unchecked(869usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 54usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(0u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                let mut t_addr: BabyBearExt6 =
                    external_challenges.permutation_argument_linearization_challenges[0usize];
                field_ops::mul_assign_by_base(
                    &mut t_addr,
                    &BabyBearField::from_reduced_raw_repr(1207959527u32),
                );
                field_ops::add_assign(&mut expected, &t_addr);
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[2usize];
                    let mut ts_low = *state.prev_claims.get_unchecked(157usize);
                    field_ops::add_assign_base(
                        &mut ts_low,
                        &BabyBearField::from_reduced_raw_repr(536870908u32),
                    );
                    field_ops::mul_assign(&mut t_ts, &ts_low);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_ts: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[3usize];
                    let ts_high = *state.prev_claims.get_unchecked(158usize);
                    field_ops::mul_assign(&mut t_ts, &ts_high);
                    field_ops::add_assign(&mut expected, &t_ts);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[4usize];
                    let val_claim = *state.prev_claims.get_unchecked(154usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                {
                    let mut t_val: BabyBearExt6 =
                        external_challenges.permutation_argument_linearization_challenges[5usize];
                    let val_claim = *state.prev_claims.get_unchecked(155usize);
                    field_ops::mul_assign(&mut t_val, &val_claim);
                    field_ops::add_assign(&mut expected, &t_val);
                }
                let cached = *state.prev_claims.get_unchecked(870usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 55usize));
                }
            }
            {
                let mut expected: BabyBearExt6 =
                    external_challenges.permutation_argument_additive_part;
                let c_addr_space = BabyBearField::from_reduced_raw_repr(0u32);
                field_ops::add_assign_base(&mut expected, &c_addr_space);
                let mut t_addr: BabyBearExt6 =
                    external_challenges.permutation_argument_linearization_challenges[0usize];
                field_ops::mul_assign_by_base(
                    &mut t_addr,
                    &BabyBearField::from_reduced_raw_repr(1879043922u32),
                );
                field_ops::add_assign(&mut expected, &t_addr);
                let cached = *state.prev_claims.get_unchecked(871usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, 56usize));
                }
            }
            check_virtual_setup_range_check_16bits::<E>(&state)?;
            check_virtual_setup_range_check_timestamp::<E>(&state)?;
            state.batching_challenge = next_batching;
            debug_assert_eq!(state.prev_point.len(), fc_len);
            #[cfg(feature = "verifier_stats")]
            verifier_common::stats::log("GKR MAIN LAYER 0");
        }
        read_and_verify_pow::<I>(ts, BATCHED_PROXIMITY_POW_BITS, nd_source);
        state.batching_challenge = draw_single_field_el_after_pow(ts);
        let permutation_read_product: BabyBearExt6;
        let permutation_write_product: BabyBearExt6;
        let inits_and_teardowns_read_product: BabyBearExt6 = BabyBearExt6::ONE;
        let inits_and_teardowns_write_product: BabyBearExt6 = BabyBearExt6::ONE;
        {
            let mut read_product = BabyBearExt6::ONE;
            for i in 0..16usize {
                let eval = *evals_slice.get_unchecked(i);
                field_ops::mul_assign(&mut read_product, &eval);
            }
            let mut write_product = BabyBearExt6::ONE;
            for i in 0..16usize {
                let eval = *evals_slice.get_unchecked(16usize + i);
                field_ops::mul_assign(&mut write_product, &eval);
            }
            permutation_read_product = read_product;
            permutation_write_product = write_product;
        }
        {
            let mut acc_num = BabyBearExt6::ZERO;
            let mut acc_den = BabyBearExt6::ONE;
            for i in 0..16usize {
                let n = *evals_slice.get_unchecked(32usize + i);
                let d = *evals_slice.get_unchecked(48usize + i);
                field_ops::mul_assign(&mut acc_num, &d);
                let mut t = n;
                field_ops::mul_assign(&mut t, &acc_den);
                field_ops::add_assign(&mut acc_num, &t);
                field_ops::mul_assign(&mut acc_den, &d);
            }
            if !acc_num.is_zero() || acc_den.is_zero() {
                return Err(E::gkr_lookup_identity_failed(0usize));
            }
        }
        {
            let mut acc_num = BabyBearExt6::ZERO;
            let mut acc_den = BabyBearExt6::ONE;
            for i in 0..16usize {
                let n = *evals_slice.get_unchecked(64usize + i);
                let d = *evals_slice.get_unchecked(80usize + i);
                field_ops::mul_assign(&mut acc_num, &d);
                let mut t = n;
                field_ops::mul_assign(&mut t, &acc_den);
                field_ops::add_assign(&mut acc_num, &t);
                field_ops::mul_assign(&mut acc_den, &d);
            }
            if !acc_num.is_zero() || acc_den.is_zero() {
                return Err(E::gkr_lookup_identity_failed(1usize));
            }
        }
        {
            let mut acc_num = BabyBearExt6::ZERO;
            let mut acc_den = BabyBearExt6::ONE;
            for i in 0..16usize {
                let n = *evals_slice.get_unchecked(96usize + i);
                let d = *evals_slice.get_unchecked(112usize + i);
                field_ops::mul_assign(&mut acc_num, &d);
                let mut t = n;
                field_ops::mul_assign(&mut t, &acc_den);
                field_ops::add_assign(&mut acc_num, &t);
                field_ops::mul_assign(&mut acc_den, &d);
            }
            if !acc_num.is_zero() || acc_den.is_zero() {
                return Err(E::gkr_lookup_identity_failed(2usize));
            }
        }
        #[cfg(feature = "verifier_stats")]
        verifier_common::stats::log("GKR MAIN OUTPUT");
        Ok(GKRVerifierOutput {
            permutation_read_product,
            permutation_write_product,
            inits_and_teardowns_read_product,
            inits_and_teardowns_write_product,
            whir_batching_challenge: state.batching_challenge,
        })
    }
}
pub struct VerifierImplementation;
impl
    ::verifier_common::ConcreteVerifierImpl<
        BabyBearField,
        BabyBearExt6,
        INIT_AND_TEARDOWN_SETS,
        EXTERNAL_CHALLENGES_FLATTENED_SIZE,
        CAP_SIZE,
        NUM_MEMORY_COMMITS,
        NUM_WITNESS_COMMITS,
        NUM_SETUP_COMMITS,
        PADDING_WORDS,
        CLAIM_POINT_CAPACITY,
        GKR_ADDRS,
    > for VerifierImplementation
{
    #[inline(always)]
    fn verify_gkr<I: NonDeterminismSource<BabyBearField>, E: ErrorCreator>(
        external_challenges: &GKRExternalChallenges<BabyBearField, BabyBearExt6>,
        initial_transcript: &ConcreteInitialTranscript,
        transcript_state: &mut ::verifier_common::structs::TranscriptState,
        nd_source: &mut I,
        claim_point: &mut LazyVec<BabyBearExt6, CLAIM_POINT_CAPACITY>,
        base_layer_claims: &mut LazyVec<BabyBearExt6, GKR_ADDRS>,
    ) -> Result<ConcreteGKRVerifierOutput, E::Error> {
        verify_gkr::<I, E>(
            external_challenges,
            initial_transcript,
            transcript_state,
            nd_source,
            claim_point,
            base_layer_claims,
        )
    }
    #[inline(always)]
    fn verify_whir<I: NonDeterminismSource<BabyBearField>, E: ErrorCreator>(
        initial_transcript: &ConcreteInitialTranscript,
        transcript_state: &mut ::verifier_common::structs::TranscriptState,
        whir_batching_challenge: BabyBearExt6,
        base_layer_claims: &[BabyBearExt6],
        initial_claim_point: &[BabyBearExt6],
        nd_source: &mut I,
    ) -> Result<(), E::Error> {
        super::whir::verify_whir::<I, E>(
            initial_transcript,
            transcript_state,
            whir_batching_challenge,
            base_layer_claims,
            initial_claim_point,
            nd_source,
        )
    }
}
